/*
 *  Copyright 2026 Budapest University of Technology and Economics
 *
 *  Licensed under the Apache License, Version 2.0 (the "License");
 *  you may not use this file except in compliance with the License.
 *  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */
package hu.bme.mit.theta.common.logging;

import java.lang.management.ManagementFactory;
import java.util.Arrays;
import java.util.IllegalFormatException;
import java.util.Locale;

/**
 * Base class for loggers. Only prints entries above a given level.
 *
 * <p>With timestamps enabled, every output line starts with the milliseconds elapsed since the JVM
 * started and a tab, e.g. {@code "1523.4\tIteration 3"}. Text that continues a line started by an
 * earlier write (such as {@code "Checking trace..."} followed by {@code "done"}) is not stamped
 * again.
 */
public abstract class BaseLogger implements Logger {

    private final Level minLevel;
    private final boolean timestamps;
    private final long startNanos;
    private final double startUptimeMs;
    private boolean atLineStart = true;

    public BaseLogger(final Level minLevel) {
        this(minLevel, false);
    }

    public BaseLogger(final Level minLevel, final boolean timestamps) {
        this.minLevel = minLevel;
        this.timestamps = timestamps;
        this.startNanos = System.nanoTime();
        this.startUptimeMs = timestamps ? jvmUptimeMs() : 0;
    }

    @Override
    public Logger write(final Level level, final String pattern, final Object... objects) {
        if (level.ordinal() <= minLevel.ordinal()) {
            final String str = format(pattern, objects);
            if (timestamps) {
                writeStamped(str);
            } else {
                writeStr(str);
            }
        }
        return this;
    }

    private synchronized void writeStamped(final String str) {
        if (str.isEmpty()) {
            return;
        }
        final String stamp =
                String.format(
                        Locale.ROOT,
                        "%.1f\t",
                        startUptimeMs + (System.nanoTime() - startNanos) / 1_000_000.0);
        final StringBuilder sb = new StringBuilder(str.length() + 16);
        int from = 0;
        while (from < str.length()) {
            final int nl = str.indexOf('\n', from);
            final int end = nl < 0 ? str.length() : nl + 1;
            if (atLineStart) {
                sb.append(stamp);
            }
            sb.append(str, from, end);
            atLineStart = nl >= 0;
            from = end;
        }
        writeStr(sb.toString());
    }

    private static double jvmUptimeMs() {
        try {
            return ManagementFactory.getRuntimeMXBean().getUptime();
        } catch (final RuntimeException | LinkageError e) {
            return 0;
        }
    }

    // Callers interpolate names and solver output into the pattern, which may contain a stray '%'.
    private static String format(final String pattern, final Object... objects) {
        try {
            return String.format(pattern, objects);
        } catch (final IllegalFormatException e) {
            final String raw = pattern.replace("%n", System.lineSeparator());
            return objects.length == 0 ? raw : raw + " " + Arrays.toString(objects);
        }
    }

    protected abstract void writeStr(String str);
}

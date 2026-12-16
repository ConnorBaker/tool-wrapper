mkdir -p "$out"
bash ${VERIFICATION}/projections/support/raw-signals.sh ${GLIBC_SOURCE} ${MUSL_SOURCE} ${LINUX_SOURCE} ${VENDOR} "$out"

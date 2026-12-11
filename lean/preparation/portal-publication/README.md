# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp additive loss of the threshold rule under repeated increases

## Original statement

    Fix a real reset price $K>0$ and an integer $P\ge 3$. Consider all finite sessions with exactly $P$ runs whose rates increase strictly from one run to the next, allowing the first rate to be zero. What is the least coefficient $B_P$ for which the threshold schedule $r^{\mathrm{thr}}$ always satisfies
    $$
    C_{r^{\mathrm{thr}}}(S)-C_{r^\star}(S)\le B_PK,
    $$
    where $r^\star$ minimizes cost with hindsight?
    
    The registered answer is $B_P=P$. For every $K>0$ and $P\ge 3$, prove that every such session and every comparator schedule $r$ satisfy
    $$
    C_{r^{\mathrm{thr}}}(S)-C_r(S)\le PK,
    $$
    and that for every real $\eta>0$ there is a session with exactly $P$ runs of strictly increasing rates and a comparator schedule $r$ with
    $$
    C_{r^{\mathrm{thr}}}(S)-C_r(S)>(P-\eta)K.
    $$
    Since the set of schedules on a fixed session is finite, these two clauses give the upper bound and sharpness against the hindsight optimum.

## Source or original work

    Vasco Schiavo, A Sharp Additive Bound for the Threshold Rule in Repeated Rent-or-Buy, arXiv preprint, version one, 2026. Second open question at the end of Section Five, subsection B, on page fifteen of the PDF. The model and threshold rule are in Section Two, Definitions Two through Five, on pages three and four.

## Definitions and assumptions

    A session $S$ of horizon $T\ge 2$ has schedule-independent real increments $a_1,\ldots,a_{T-1}\ge 0$. A run is a maximal contiguous block of equal increments. The increment sequence here is weakly increasing, so its $P$ runs are separated by exactly $P-1$ strict increases.
    
    A schedule $r=(r_1,\ldots,r_T)\in\{0,1\}^T$ resets on call $t$ when $r_t=1$. The incoming history and total cost are
    $$
    h_1=0,\qquad h_{t+1}=(1-r_t)h_t+a_t\quad (1\le t<T),\qquad
    C_r(S)=\sum_{t=1}^T(h_t+r_tK).
    $$
    Each call pays its full incoming history, including reset calls and the final call. No reset is required after the final call.
    
    The threshold rule sees only the increments preceding its current call. Start with $\mathrm{acc}_1=0$. On call $t$ its own incoming history $h_t$ determines the action by
    $$
    (r_t,\mathrm{acc}_{t+1})=
    \begin{cases}
    (1,0) & \text{if }\mathrm{acc}_t+h_t\ge K,\\
    (0,\mathrm{acc}_t+h_t) & \text{if }\mathrm{acc}_t+h_t<K.
    \end{cases}
    $$
    The rule uses the same test on the final call. A comparator may choose its whole schedule with hindsight.

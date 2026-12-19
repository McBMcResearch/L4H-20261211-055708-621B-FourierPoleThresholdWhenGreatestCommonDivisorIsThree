import Target

/-!
Disproof of 621B (FourierPoleThresholdWhenGreatestCommonDivisorIsThree).

For n = 6, k = 3 (gcd(6, 3) = 3) and alpha = 1, beta = 0, the conjectured greatest
threshold is n - k = 3. We show that lam = 13 / 4 > 3 still preserves positive
semidefiniteness of tau(X) - lam * hadamard(v v*, X) for all PSD 6x6 complex
matrices X. By spectral decomposition it suffices to check rank-1 PSD matrices
X = w w*. On positive w, normalizing by the diagonal entries d_a = 3|w_a|^2 +
|w_(a-1)|^2 + |w_(a-2)|^2 + |w_(a-3)|^2 reduces positivity to a 2x2 Gram-matrix
inequality governed by two degree-6 Z_6-symmetric homogeneous polynomials in
q_a = |w_a|^2, both certified as explicit nonnegative sums of Z_6-orbits of
elementary squares q^g (q_i - q_j)^2. General w follows by continuity.
-/

private def cycSum (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q0 q1 q2 q3 q4 q5 : ℝ) : ℝ :=
  f q0 q1 q2 q3 q4 q5 + f q1 q2 q3 q4 q5 q0 + f q2 q3 q4 q5 q0 q1 +
  f q3 q4 q5 q0 q1 q2 + f q4 q5 q0 q1 q2 q3 + f q5 q0 q1 q2 q3 q4

private lemma cycSum_nonneg (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 →
      0 ≤ f a0 a1 a2 a3 a4 a5)
    {q0 q1 q2 q3 q4 q5 : ℝ} (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h3 : 0 ≤ q3) (h4 : 0 ≤ q4) (h5 : 0 ≤ q5) :
    0 ≤ cycSum f q0 q1 q2 q3 q4 q5 := by
  unfold cycSum
  have := hf q0 q1 q2 q3 q4 q5 h0 h1 h2 h3 h4 h5
  have := hf q1 q2 q3 q4 q5 q0 h1 h2 h3 h4 h5 h0
  have := hf q2 q3 q4 q5 q0 q1 h2 h3 h4 h5 h0 h1
  have := hf q3 q4 q5 q0 q1 q2 h3 h4 h5 h0 h1 h2
  have := hf q4 q5 q0 q1 q2 q3 h4 h5 h0 h1 h2 h3
  have := hf q5 q0 q1 q2 q3 q4 h5 h0 h1 h2 h3 h4
  linarith

set_option maxHeartbeats 800000 in
private lemma poly_one_minus_S (q0 q1 q2 q3 q4 q5 : ℝ)
    (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2) (h3 : 0 ≤ q3) (h4 : 0 ≤ q4) (h5 : 0 ≤ q5) :
    0 ≤ ((12 : ℝ) * ((3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q0 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q1 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q2 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) - q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1))) := by
  have hid : ((12 : ℝ) * ((3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q0 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q1 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q2 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) - q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1))) =
  (((((((((12 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q5 ^ 4 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((24 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q5 ^ 4 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((161 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 2 * q5 ^ 2 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((31 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 ^ 2 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((12 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q5 ^ 2 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((69 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q5 ^ 2 * (q4 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((68 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q5 ^ 2 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((134 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  ((((((96 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 3 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((24 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((36 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q5 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((48 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((28 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q4 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((38 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((1058 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((10 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((72 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 * q5 ^ 3 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))))) +
  (((((((24 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((144 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((82 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((84 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((36 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((146 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((108 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  ((((((35 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((36 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((59 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((84 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((38 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((137 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((17 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((342 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((7 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5))))))) +
  ((((((((24 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 3 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((32 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((62 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((12 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((46 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q4 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((96 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((326 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((108 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  ((((((49 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q5 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((2 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((350 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((34 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q4 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((47 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((100 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q5 ^ 3 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((16 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((8 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))))) +
  (((((((138 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((56 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((36 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((18 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 3 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((6 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 3 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((142 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((18 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q2 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((92 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((174 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5))))) +
  ((((((138 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((536 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((156 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((364 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5))) +
  (((((144 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((688 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((48 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((152 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q5 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((256 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5)))))))) := by
    unfold cycSum
    push_cast
    ring
  rw [hid]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 12) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (pow_nonneg h5 4) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 24) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (pow_nonneg h5 4) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 161) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 31) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h4 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 12) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 69) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 68) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 134) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 96) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 24) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 36) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 48) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 28) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 38) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1058) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 10) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 72) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h4) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 24) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 144) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 82) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 84) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 36) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 146) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 108) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 35) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 36) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 59) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 84) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 38) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 137) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 17) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 342) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 7) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 24) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 32) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 62) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 12) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 46) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 96) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 326) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 108) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 49) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 2) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 350) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 34) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 47) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 100) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h2) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 16) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 8) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 138) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 56) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 36) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 18) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 6) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 142) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 18) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 92) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 174) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 138) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 536) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 156) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 364) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 144) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 688) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 48) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 152) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 256) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))))))


set_option maxHeartbeats 800000 in
private lemma poly_F_13_24 (q0 q1 q2 q3 q4 q5 : ℝ)
    (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2) (h3 : 0 ≤ q3) (h4 : 0 ≤ q4) (h5 : 0 ≤ q5) :
    0 ≤ ((48 : ℝ) * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - (74 : ℝ) * (q0 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q2 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1)) + (78 : ℝ) * (q0 * q1 * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q0 * q2 * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q0 * q4 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q0 * q5 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) + q1 * q2 * (3 * q0 + q5 + q4 + q3) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * q3 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) + q2 * q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q2 * q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q3 * q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q5 + q4 + q3 + q2) + q3 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) + q4 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0))) := by
  have hid : ((48 : ℝ) * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) - (74 : ℝ) * (q0 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q2 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1)) + (78 : ℝ) * (q0 * q1 * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q0 * q2 * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q0 * q4 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q0 * q5 * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) + q1 * q2 * (3 * q0 + q5 + q4 + q3) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * q3 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q1 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0) * (3 * q4 + q3 + q2 + q1) + q2 * q3 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q4 + q3 + q2 + q1) * (3 * q5 + q4 + q3 + q2) + q2 * q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q3 + q2 + q1 + q0) * (3 * q5 + q4 + q3 + q2) + q3 * q4 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q5 + q4 + q3 + q2) + q3 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q4 + q3 + q2 + q1) + q4 * q5 * (3 * q0 + q5 + q4 + q3) * (3 * q1 + q0 + q5 + q4) * (3 * q2 + q1 + q0 + q5) * (3 * q3 + q2 + q1 + q0))) =
  (((((((((60 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q5 ^ 4 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((6 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q5 ^ 2 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((234 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 2 * q5 ^ 2 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((217 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 ^ 2 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((31 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q5 ^ 2 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((39 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q5 ^ 2 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((2 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q5 ^ 2 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((4 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q5 ^ 2 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 ^ 2 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((167 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q5 ^ 2 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5))))) +
  ((((((268 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((69 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((61 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 3 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((27 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((2 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((95 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 ^ 3 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 2 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((50 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5))) +
  ((((40 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q4 * q5 ^ 3 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((73 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))))) +
  (((((((428 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((17 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((42 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((82 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((118 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((52 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((255 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q4 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q4 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((132 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q4 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5))))) +
  ((((((115 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q4 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((9 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((66 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((26 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((5 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((35 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((23 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q5 ^ 3 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((113 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 3 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5))) +
  ((((318 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 ^ 3 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((544 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q3 * q4 ^ 2 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((261 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5))))))) +
  ((((((((19 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((183 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((51 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((13 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((241 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((244 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 ^ 2 * q3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((136 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q3 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((185 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5))))) +
  ((((((10 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((56 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q0 ^ 2 * q3 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((97 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q5 ^ 3 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q5 - q3) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((23 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q5 ^ 3 * (q4 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((7 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q5 ^ 3 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((73 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5))) +
  ((((69 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((3 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q5 ^ 3 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((2 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q5 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))))) +
  (((((((164 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((66 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((605 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q4 ^ 2 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((244 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 ^ 2 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 ^ 2 * q2 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((194 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((5 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q3 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((336 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((537 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q2 * q3 * q4 * q5 * (q2 - q1) ^ 2) q0 q1 q2 q3 q4 q5))))) +
  ((((((2 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q5 - q4) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((466 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5)) +
  ((((30 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q4 - q3) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((194 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((529 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q3 - q2) ^ 2) q0 q1 q2 q3 q4 q5)))) +
  (((((435 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((1 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q2 - q0) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((116 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q3 * q4 * q5 * (q1 - q0) ^ 2) q0 q1 q2 q3 q4 q5))) +
  ((((142 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q5 - q2) ^ 2) q0 q1 q2 q3 q4 q5) +
  ((((435 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q4 - q1) ^ 2) q0 q1 q2 q3 q4 q5) +
  (((34 : ℕ) : ℝ) * cycSum (fun q0 q1 q2 q3 q4 q5 => q1 * q2 * q4 * q5 * (q3 - q0) ^ 2) q0 q1 q2 q3 q4 q5)))))))) := by
    unfold cycSum
    push_cast
    ring
  rw [hid]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 60) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (pow_nonneg h5 4) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 6) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 234) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 217) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h4 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 31) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 39) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 2) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 4) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h4 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 167) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 2) (pow_nonneg h5 2)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 268) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 69) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 61) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 27) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 2) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 95) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h4 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h3 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 50) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 40) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h4) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 73) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 428) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 17) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 42) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 82) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 118) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 52) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 255) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 132) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 115) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 9) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 66) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 26) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 5) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 35) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 23) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h3) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 113) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 318) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (pow_nonneg h3 3) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 544) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h3) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 261) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 19) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 183) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 51) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 13) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 241) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 244) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h2 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 136) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 185) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 10) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 56) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 2) (h3)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 97) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h2) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 23) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h2) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 7) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h2) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 73) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 69) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 3) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (h2) (pow_nonneg h5 3)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 2) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 164) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 66) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 605) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h4 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 244) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (h2) (pow_nonneg h3 2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 2) (h2)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 194) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 5) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 336) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 537) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h2) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 2) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 466) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 30) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 194) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 529) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg 435) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 116) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h3)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))) (add_nonneg (mul_nonneg (Nat.cast_nonneg 142) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (add_nonneg (mul_nonneg (Nat.cast_nonneg 435) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)) (mul_nonneg (Nat.cast_nonneg 34) (cycSum_nonneg _ (fun _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1) (h2)) (h4)) (h5)) (sq_nonneg _)) h0 h1 h2 h3 h4 h5)))))))))


private lemma sum_normSq_sub_two (x a b : Fin 6 → ℂ) (α β : ℂ) :
    0 ≤ (Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j))
      - 2 * (star α * (Finset.univ.sum fun j : Fin 6 => star (a j) * x j)
           + star β * (Finset.univ.sum fun j : Fin 6 => star (b j) * x j)).re
      + Complex.normSq α * (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j))
      + Complex.normSq β * (Finset.univ.sum fun j : Fin 6 => Complex.normSq (b j))
      + 2 * (star α * β * (Finset.univ.sum fun j : Fin 6 => star (a j) * b j)).re := by
  have h0 : 0 ≤ Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j - α * a j - β * b j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hexp : ∀ j : Fin 6,
      Complex.normSq (x j - α * a j - β * b j) =
        Complex.normSq (x j)
        - 2 * (star α * (star (a j) * x j) + star β * (star (b j) * x j)).re
        + Complex.normSq α * Complex.normSq (a j)
        + Complex.normSq β * Complex.normSq (b j)
        + 2 * (star α * β * (star (a j) * b j)).re := by
    intro j
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  simp_rw [hexp] at h0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.add_re,
    ← Finset.mul_sum, ← Complex.re_sum] at h0
  simp only [Complex.add_re, Finset.mul_sum, Complex.re_sum] at h0 ⊢
  linarith

private lemma cauchy_schwarz_fin6 (x a : Fin 6 → ℂ) :
    Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (a j) * x j) ≤
      (Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j)) *
        (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) := by
  set S := Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)
  set N := Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j)
  set u := Finset.univ.sum fun j : Fin 6 => star (a j) * x j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  by_cases hS0 : S = 0
  · have ha0 : ∀ j : Fin 6, a j = 0 := by
      intro j
      have hle : Complex.normSq (a j) ≤ S :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      have h0 : Complex.normSq (a j) = 0 := le_antisymm (hS0 ▸ hle) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp h0
    have hu0 : u = 0 := by
      show (Finset.univ.sum fun j : Fin 6 => star (a j) * x j) = 0
      simp [ha0]
    rw [hu0, hS0, Complex.normSq_zero, mul_zero]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have h := sum_normSq_sub_two x a (fun _ => 0) (u / (S : ℂ)) 0
    simp only [star_zero, zero_mul, add_zero, Complex.normSq_zero, mul_zero,
      Finset.sum_const_zero, Complex.zero_re] at h
    have hre : (star (u / (S : ℂ)) * u).re = Complex.normSq u / S := by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      have : (starRingEnd ℂ u / (S : ℂ)) * u = ((Complex.normSq u : ℂ) / (S : ℂ)) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [this, ← Complex.ofReal_div, Complex.ofReal_re]
    have hns : Complex.normSq (u / (S : ℂ)) = Complex.normSq u / S ^ 2 := by
      rw [map_div₀, Complex.normSq_ofReal, sq]
    change 0 ≤ N - 2 * (star (u / (S : ℂ)) * u).re + Complex.normSq (u / (S : ℂ)) * S at h
    rw [hre, hns] at h
    have h1 : Complex.normSq u / S ^ 2 * S = Complex.normSq u / S := by field_simp
    have h2 : Complex.normSq u / S ≤ N := by linarith
    exact (div_le_iff₀ hSpos).mp h2

private lemma gram_two_vec_bound (x a b : Fin 6 → ℂ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hb_norm : (Finset.univ.sum fun j : Fin 6 => Complex.normSq (b j)) =
      (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)))
    (hS_le : (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) ≤ 1)
    (hF : 0 ≤ 1 - (1 + c) * (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) +
      c * ((Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) ^ 2 -
        Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (a j) * b j))) :
    Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (a j) * x j) +
      c * Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (b j) * x j) ≤
      Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j) := by
  set S := Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)
  set N := Finset.univ.sum fun j : Fin 6 => Complex.normSq (x j)
  set T := Finset.univ.sum fun j : Fin 6 => star (a j) * b j
  set u1 := Finset.univ.sum fun j : Fin 6 => star (a j) * x j
  set u2 := Finset.univ.sum fun j : Fin 6 => star (b j) * x j
  set Δ := S ^ 2 - Complex.normSq T
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hΔ_nn : 0 ≤ Δ := by
    have hcs := cauchy_schwarz_fin6 b a
    rw [hb_norm, ← sq] at hcs
    linarith
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, mul_zero, add_zero] at hF
    have hcs1 : Complex.normSq u1 ≤ N * S := cauchy_schwarz_fin6 x a
    have hcs2 : Complex.normSq u2 ≤ N * S := by
      have := cauchy_schwarz_fin6 x b
      rwa [hb_norm] at this
    nlinarith
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    set α : ℂ := ((S : ℂ) * u1 - T * u2) / (Δ : ℂ)
    set β : ℂ := ((S : ℂ) * u2 - star T * u1) / (Δ : ℂ)
    have hproj := sum_normSq_sub_two x a b α β
    rw [hb_norm] at hproj
    have hident :
        (2 * (star α * u1 + star β * u2).re
          - Complex.normSq α * S - Complex.normSq β * S - 2 * (star α * β * T).re) * Δ
        = S * Complex.normSq u1 + S * Complex.normSq u2 - 2 * (star u1 * u2 * T).re := by
      have hα_re : α.re = (S * u1.re - (T.re * u2.re - T.im * u2.im)) / Δ := by
        simp [α, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hα_im : α.im = (S * u1.im - (T.re * u2.im + T.im * u2.re)) / Δ := by
        simp [α, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have hβ_re : β.re = (S * u2.re - (T.re * u1.re + T.im * u1.im)) / Δ := by
        simp [β, Complex.div_ofReal_re, Complex.mul_re, Complex.star_def, Complex.ofReal_re, Complex.ofReal_im]
      have hβ_im : β.im = (S * u2.im - (T.re * u1.im - T.im * u1.re)) / Δ := by
        simp [β, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hΔ_def : Δ = S ^ 2 - (T.re * T.re + T.im * T.im) := by
        simp [Δ, Complex.normSq_apply]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hα_re, hα_im, hβ_re, hβ_im]
      field_simp [ne_of_gt hΔ_pos]
      rw [hΔ_def]
      ring
    have hNΔ : S * Complex.normSq u1 + S * Complex.normSq u2 - 2 * (star u1 * u2 * T).re ≤ N * Δ := by
      have : (2 * (star α * u1 + star β * u2).re - Complex.normSq α * S - Complex.normSq β * S
          - 2 * (star α * β * T).re) * Δ ≤ N * Δ := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hΔ_pos)
        linarith
      linarith
    have hquad : 0 ≤ (S - Δ) * Complex.normSq u1 + (S - c * Δ) * Complex.normSq u2
        - 2 * (star u1 * u2 * T).re := by
      have hSΔ_nn : 0 ≤ S - Δ := by
        have : S - Δ = S * (1 - S) + Complex.normSq T := by simp [Δ]; ring
        have := Complex.normSq_nonneg T
        nlinarith
      by_cases hSΔ0 : S - Δ = 0
      · have hT0 : Complex.normSq T = 0 := by
          have : S - Δ = S * (1 - S) + Complex.normSq T := by simp [Δ]; ring
          have := Complex.normSq_nonneg T
          nlinarith
        have hT : T = 0 := Complex.normSq_eq_zero.mp hT0
        rw [hSΔ0, hT]
        simp only [zero_mul, mul_zero, Complex.zero_re, sub_zero, zero_add]
        have : 0 ≤ S - c * Δ := by nlinarith
        exact mul_nonneg this (Complex.normSq_nonneg u2)
      · have hSΔ_pos : 0 < S - Δ := lt_of_le_of_ne hSΔ_nn (Ne.symm hSΔ0)
        have hsq : 0 ≤ Complex.normSq (((S - Δ : ℝ) : ℂ) * u1 - T * u2) +
            Δ * (1 - (1 + c) * S + c * Δ) * Complex.normSq u2 := by
          apply add_nonneg (Complex.normSq_nonneg _)
          exact mul_nonneg (mul_nonneg (le_of_lt hΔ_pos) hF) (Complex.normSq_nonneg u2)
        have hsq_eq :
            Complex.normSq (((S - Δ : ℝ) : ℂ) * u1 - T * u2) +
              Δ * (1 - (1 + c) * S + c * Δ) * Complex.normSq u2
            = (S - Δ) * ((S - Δ) * Complex.normSq u1 + (S - c * Δ) * Complex.normSq u2
              - 2 * (star u1 * u2 * T).re) := by
          have hΔ_def : Δ = S ^ 2 - (T.re * T.re + T.im * T.im) := by
            simp [Δ, Complex.normSq_apply]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          rw [hΔ_def]
          ring
        rw [hsq_eq] at hsq
        exact nonneg_of_mul_nonneg_right hsq hSΔ_pos
    have : (Complex.normSq u1 + c * Complex.normSq u2) * Δ ≤ N * Δ := by linarith
    exact le_of_mul_le_mul_right this hΔ_pos

private noncomputable def omega6 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

private lemma omega6_re_im : omega6.re = -(1 / 2 : ℝ) ∧ omega6.im = Real.sqrt 3 / 2 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [omega6, h, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  constructor
  · rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcos]
    ring
  · rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, hsin]
    ring

private lemma omega6_normSq : Complex.normSq omega6 = 1 := by
  obtain ⟨hre, him⟩ := omega6_re_im
  rw [Complex.normSq_apply, hre, him]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma omega6_pow_eq (j : Fin 6) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) * ((j : ℕ) : ℂ) / 3) = omega6 ^ (j : ℕ) := by
  rw [omega6, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omega6_pow_three : omega6 ^ 3 = 1 := by
  rw [omega6, ← Complex.exp_nat_mul]
  have : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma omega6_normSq_tri (A0 A1 A2 : ℝ) :
    Complex.normSq ((A0 : ℂ) + omega6 * (A1 : ℂ) + omega6 ^ 2 * (A2 : ℂ)) =
      A0 ^ 2 + A1 ^ 2 + A2 ^ 2 - (A0 * A1 + A1 * A2 + A2 * A0) := by
  obtain ⟨hre, him⟩ := omega6_re_im
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2re : (omega6 ^ 2).re = -(1 / 2 : ℝ) := by
    rw [sq, Complex.mul_re, hre, him]; nlinarith
  have h2im : (omega6 ^ 2).im = -(Real.sqrt 3 / 2) := by
    rw [sq, Complex.mul_im, hre, him]; ring
  have hre_tot : ((A0 : ℂ) + omega6 * (A1 : ℂ) + omega6 ^ 2 * (A2 : ℂ)).re =
      A0 - A1 / 2 - A2 / 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre, h2re]
    ring
  have him_tot : ((A0 : ℂ) + omega6 * (A1 : ℂ) + omega6 ^ 2 * (A2 : ℂ)).im =
      (Real.sqrt 3 / 2) * (A1 - A2) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, h2im]
    ring
  rw [Complex.normSq_apply, hre_tot, him_tot]
  have : ((Real.sqrt 3 / 2) * (A1 - A2)) * ((Real.sqrt 3 / 2) * (A1 - A2)) =
      (3 / 4 : ℝ) * (A1 - A2) ^ 2 := by nlinarith
  rw [this]
  ring

private lemma hmul_one_minus_S (d0 d1 d2 d3 d4 d5 s0 s1 s2 s3 s4 s5 : ℝ) :
    (1 - (s0 + s1 + s2 + s3 + s4 + s5)) * (12 * (d0 * d1 * d2 * d3 * d4 * d5)) =
      (12 : ℝ) * (d0 * d1 * d2 * d3 * d4 * d5
        - (d0 * s0) * (d1 * d2 * d3 * d4 * d5) - (d1 * s1) * (d0 * d2 * d3 * d4 * d5)
        - (d2 * s2) * (d0 * d1 * d3 * d4 * d5) - (d3 * s3) * (d0 * d1 * d2 * d4 * d5)
        - (d4 * s4) * (d0 * d1 * d2 * d3 * d5) - (d5 * s5) * (d0 * d1 * d2 * d3 * d4)) := by
  ring

private lemma hmul_F_13_24 (d0 d1 d2 d3 d4 d5 s0 s1 s2 s3 s4 s5 : ℝ) :
    (1 - (1 + 13 / 24) * (s0 + s1 + s2 + s3 + s4 + s5) +
      13 / 24 * ((s0 + s1 + s2 + s3 + s4 + s5) ^ 2 -
        ((s0 + s3) ^ 2 + (s1 + s4) ^ 2 + (s2 + s5) ^ 2 -
          ((s0 + s3) * (s1 + s4) + (s1 + s4) * (s2 + s5) + (s2 + s5) * (s0 + s3))))) *
      (48 * (d0 * d1 * d2 * d3 * d4 * d5)) =
    (48 : ℝ) * (d0 * d1 * d2 * d3 * d4 * d5) -
      (74 : ℝ) * ((d0 * s0) * (d1 * d2 * d3 * d4 * d5) + (d1 * s1) * (d0 * d2 * d3 * d4 * d5) +
        (d2 * s2) * (d0 * d1 * d3 * d4 * d5) + (d3 * s3) * (d0 * d1 * d2 * d4 * d5) +
        (d4 * s4) * (d0 * d1 * d2 * d3 * d5) + (d5 * s5) * (d0 * d1 * d2 * d3 * d4)) +
      (78 : ℝ) * ((d0 * s0) * (d1 * s1) * (d2 * d3 * d4 * d5) + (d0 * s0) * (d2 * s2) * (d1 * d3 * d4 * d5) +
        (d0 * s0) * (d4 * s4) * (d1 * d2 * d3 * d5) + (d0 * s0) * (d5 * s5) * (d1 * d2 * d3 * d4) +
        (d1 * s1) * (d2 * s2) * (d0 * d3 * d4 * d5) + (d1 * s1) * (d3 * s3) * (d0 * d2 * d4 * d5) +
        (d1 * s1) * (d5 * s5) * (d0 * d2 * d3 * d4) + (d2 * s2) * (d3 * s3) * (d0 * d1 * d4 * d5) +
        (d2 * s2) * (d4 * s4) * (d0 * d1 * d3 * d5) + (d3 * s3) * (d4 * s4) * (d0 * d1 * d2 * d5) +
        (d3 * s3) * (d5 * s5) * (d0 * d1 * d2 * d4) + (d4 * s4) * (d5 * s5) * (d0 * d1 * d2 * d3)) := by
  ring

private lemma quad_rank_one_pos (w u : Fin 6 → ℂ) (hw : ∀ j, w j ≠ 0) :
    0 ≤ (Finset.univ.sum fun j : Fin 6 =>
      (3 * Complex.normSq (w j) + Complex.normSq (w (j - 1)) +
        Complex.normSq (w (j - 2)) + Complex.normSq (w (j - 3))) * Complex.normSq (u j))
      - Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * w j)
      - (13 / 24 : ℝ) * Complex.normSq (Finset.univ.sum fun j : Fin 6 =>
          star (u j) * omega6 ^ (j : ℕ) * w j) := by
  set q : Fin 6 → ℝ := fun j => Complex.normSq (w j)
  set d : Fin 6 → ℝ := fun j => 3 * q j + q (j - 1) + q (j - 2) + q (j - 3)
  have hq_pos : ∀ j, 0 < q j := fun j => Complex.normSq_pos.mpr (hw j)
  have hd_pos : ∀ j, 0 < d j := fun j => by
    have := hq_pos j; have := hq_pos (j - 1); have := hq_pos (j - 2); have := hq_pos (j - 3)
    dsimp only [d]; linarith
  set x : Fin 6 → ℂ := fun j => ((Real.sqrt (d j) : ℝ) : ℂ) * u j
  set a : Fin 6 → ℂ := fun j => w j / ((Real.sqrt (d j) : ℝ) : ℂ)
  set b : Fin 6 → ℂ := fun j => omega6 ^ (j : ℕ) * a j
  have hx_ns : ∀ j, Complex.normSq (x j) = d j * Complex.normSq (u j) := fun j => by
    simp only [x, map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt (hd_pos j))]
  have ha_ns : ∀ j, Complex.normSq (a j) = q j / d j := fun j => by
    simp only [a, map_div₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt (hd_pos j)), q]
  have hb_ns : ∀ j, Complex.normSq (b j) = Complex.normSq (a j) := fun j => by
    simp only [b, map_mul, map_pow, omega6_normSq, one_pow, one_mul]
  have hax : ∀ j, star (a j) * x j = star (w j) * u j := fun j => by
    have hsd : ((Real.sqrt (d j) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hd_pos j)))
    simp only [x, a, star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hsd]
  have hbx : ∀ j, star (b j) * x j = star (omega6 ^ (j : ℕ) * w j) * u j := fun j => by
    have hsd : ((Real.sqrt (d j) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hd_pos j)))
    simp only [x, b, a, star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hsd]
  have hab : ∀ j, star (a j) * b j = omega6 ^ (j : ℕ) * ((q j / d j : ℝ) : ℂ) := fun j => by
    simp only [a, b, star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (d j) : ℝ) : ℂ) * ((Real.sqrt (d j) : ℝ) : ℂ) = (d j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hd_pos j))]
    rw [show starRingEnd ℂ (w j) / (Real.sqrt (d j) : ℂ) *
        (omega6 ^ (j : ℕ) * (w j / (Real.sqrt (d j) : ℂ))) =
        omega6 ^ (j : ℕ) * ((starRingEnd ℂ (w j) * w j) /
          ((Real.sqrt (d j) : ℂ) * (Real.sqrt (d j) : ℂ))) by ring]
    rw [mul_comm (starRingEnd ℂ (w j)) (w j), Complex.mul_conj, hsq]
    push_cast; ring
  have hD_pos : 0 < d 0 * d 1 * d 2 * d 3 * d 4 * d 5 := by
    have := hd_pos 0; have := hd_pos 1; have := hd_pos 2
    have := hd_pos 3; have := hd_pos 4; have := hd_pos 5
    positivity
  set s0 := q 0 / d 0
  set s1 := q 1 / d 1
  set s2 := q 2 / d 2
  set s3 := q 3 / d 3
  set s4 := q 4 / d 4
  set s5 := q 5 / d 5
  have hs0 : d 0 * s0 = q 0 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 0))
  have hs1 : d 1 * s1 = q 1 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 1))
  have hs2 : d 2 * s2 = q 2 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 2))
  have hs3 : d 3 * s3 = q 3 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 3))
  have hs4 : d 4 * s4 = q 4 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 4))
  have hs5 : d 5 * s5 = q 5 := mul_div_cancel₀ _ (ne_of_gt (hd_pos 5))
  have hS_eq : (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) =
      s0 + s1 + s2 + s3 + s4 + s5 := by
    simp_rw [ha_ns]
    rw [Fin.sum_univ_six]
  have hS_le : (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) ≤ 1 := by
    rw [hS_eq]
    have hpoly := poly_one_minus_S (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
      (le_of_lt (hq_pos 0)) (le_of_lt (hq_pos 1)) (le_of_lt (hq_pos 2))
      (le_of_lt (hq_pos 3)) (le_of_lt (hq_pos 4)) (le_of_lt (hq_pos 5))
    have hd0 : d 0 = 3 * q 0 + q 5 + q 4 + q 3 := rfl
    have hd1 : d 1 = 3 * q 1 + q 0 + q 5 + q 4 := rfl
    have hd2 : d 2 = 3 * q 2 + q 1 + q 0 + q 5 := rfl
    have hd3 : d 3 = 3 * q 3 + q 2 + q 1 + q 0 := rfl
    have hd4 : d 4 = 3 * q 4 + q 3 + q 2 + q 1 := rfl
    have hd5 : d 5 = 3 * q 5 + q 4 + q 3 + q 2 := rfl
    rw [← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5] at hpoly
    have hmul : (1 - (s0 + s1 + s2 + s3 + s4 + s5)) * (12 * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5)) =
        (12 : ℝ) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5
          - q 0 * (d 1 * d 2 * d 3 * d 4 * d 5) - q 1 * (d 0 * d 2 * d 3 * d 4 * d 5)
          - q 2 * (d 0 * d 1 * d 3 * d 4 * d 5) - q 3 * (d 0 * d 1 * d 2 * d 4 * d 5)
          - q 4 * (d 0 * d 1 * d 2 * d 3 * d 5) - q 5 * (d 0 * d 1 * d 2 * d 3 * d 4)) := by
      have h := hmul_one_minus_S (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) s0 s1 s2 s3 s4 s5
      rwa [hs0, hs1, hs2, hs3, hs4, hs5] at h
    have h1 : 0 ≤ (1 - (s0 + s1 + s2 + s3 + s4 + s5)) * (12 * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5)) := by
      rw [hmul]; simpa only [mul_assoc] using hpoly
    have h2 : 0 ≤ 1 - (s0 + s1 + s2 + s3 + s4 + s5) :=
      nonneg_of_mul_nonneg_left h1 (by positivity)
    exact sub_nonneg.mp h2
  have hT_eq : (Finset.univ.sum fun j : Fin 6 => star (a j) * b j) =
      ((s0 + s3 : ℝ) : ℂ) + omega6 * ((s1 + s4 : ℝ) : ℂ) + omega6 ^ 2 * ((s2 + s5 : ℝ) : ℂ) := by
    simp_rw [hab]
    rw [Fin.sum_univ_six]
    have h3 : omega6 ^ 3 = 1 := omega6_pow_three
    have h4 : omega6 ^ 4 = omega6 := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, h3, one_mul, pow_one]
    have h5 : omega6 ^ 5 = omega6 ^ 2 := by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, h3, one_mul]
    change omega6 ^ 0 * (s0 : ℂ) + omega6 ^ 1 * (s1 : ℂ) + omega6 ^ 2 * (s2 : ℂ) +
      omega6 ^ 3 * (s3 : ℂ) + omega6 ^ 4 * (s4 : ℂ) + omega6 ^ 5 * (s5 : ℂ) = _
    rw [pow_zero, pow_one, h3, h4, h5]
    push_cast; ring
  have hF : 0 ≤ 1 - (1 + (13 / 24 : ℝ)) * (Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) +
      (13 / 24 : ℝ) * ((Finset.univ.sum fun j : Fin 6 => Complex.normSq (a j)) ^ 2 -
        Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (a j) * b j)) := by
    rw [hS_eq, hT_eq, omega6_normSq_tri]
    have hpoly := poly_F_13_24 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
      (le_of_lt (hq_pos 0)) (le_of_lt (hq_pos 1)) (le_of_lt (hq_pos 2))
      (le_of_lt (hq_pos 3)) (le_of_lt (hq_pos 4)) (le_of_lt (hq_pos 5))
    have hd0 : d 0 = 3 * q 0 + q 5 + q 4 + q 3 := rfl
    have hd1 : d 1 = 3 * q 1 + q 0 + q 5 + q 4 := rfl
    have hd2 : d 2 = 3 * q 2 + q 1 + q 0 + q 5 := rfl
    have hd3 : d 3 = 3 * q 3 + q 2 + q 1 + q 0 := rfl
    have hd4 : d 4 = 3 * q 4 + q 3 + q 2 + q 1 := rfl
    have hd5 : d 5 = 3 * q 5 + q 4 + q 3 + q 2 := rfl
    rw [← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5] at hpoly
    have hmul :
        (1 - (1 + 13 / 24) * (s0 + s1 + s2 + s3 + s4 + s5) +
          13 / 24 * ((s0 + s1 + s2 + s3 + s4 + s5) ^ 2 -
            ((s0 + s3) ^ 2 + (s1 + s4) ^ 2 + (s2 + s5) ^ 2 -
              ((s0 + s3) * (s1 + s4) + (s1 + s4) * (s2 + s5) + (s2 + s5) * (s0 + s3))))) *
          (48 * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5)) =
        (48 : ℝ) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5) -
          (74 : ℝ) * (q 0 * (d 1 * d 2 * d 3 * d 4 * d 5) + q 1 * (d 0 * d 2 * d 3 * d 4 * d 5) +
            q 2 * (d 0 * d 1 * d 3 * d 4 * d 5) + q 3 * (d 0 * d 1 * d 2 * d 4 * d 5) +
            q 4 * (d 0 * d 1 * d 2 * d 3 * d 5) + q 5 * (d 0 * d 1 * d 2 * d 3 * d 4)) +
          (78 : ℝ) * (q 0 * q 1 * (d 2 * d 3 * d 4 * d 5) + q 0 * q 2 * (d 1 * d 3 * d 4 * d 5) +
            q 0 * q 4 * (d 1 * d 2 * d 3 * d 5) + q 0 * q 5 * (d 1 * d 2 * d 3 * d 4) +
            q 1 * q 2 * (d 0 * d 3 * d 4 * d 5) + q 1 * q 3 * (d 0 * d 2 * d 4 * d 5) +
            q 1 * q 5 * (d 0 * d 2 * d 3 * d 4) + q 2 * q 3 * (d 0 * d 1 * d 4 * d 5) +
            q 2 * q 4 * (d 0 * d 1 * d 3 * d 5) + q 3 * q 4 * (d 0 * d 1 * d 2 * d 5) +
            q 3 * q 5 * (d 0 * d 1 * d 2 * d 4) + q 4 * q 5 * (d 0 * d 1 * d 2 * d 3)) := by
      have h := hmul_F_13_24 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) s0 s1 s2 s3 s4 s5
      rwa [hs0, hs1, hs2, hs3, hs4, hs5] at h
    have h1 : 0 ≤ (1 - (1 + 13 / 24) * (s0 + s1 + s2 + s3 + s4 + s5) +
          13 / 24 * ((s0 + s1 + s2 + s3 + s4 + s5) ^ 2 -
            ((s0 + s3) ^ 2 + (s1 + s4) ^ 2 + (s2 + s5) ^ 2 -
              ((s0 + s3) * (s1 + s4) + (s1 + s4) * (s2 + s5) + (s2 + s5) * (s0 + s3))))) *
          (48 * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5)) := by
      rw [hmul]; simpa only [mul_assoc] using hpoly
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hgb := gram_two_vec_bound x a b (13 / 24) (by norm_num) (by norm_num)
    (by simp_rw [hb_ns]) hS_le hF
  have hconj1 : Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (a j) * x j) =
      Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * w j) := by
    simp_rw [hax]
    rw [← Complex.normSq_conj]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.star_def]; ring
  have hconj2 : Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (b j) * x j) =
      Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * omega6 ^ (j : ℕ) * w j) := by
    simp_rw [hbx]
    rw [← Complex.normSq_conj]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.star_def]; ring
  simp_rw [hx_ns] at hgb
  rw [hconj1, hconj2] at hgb
  linarith

private lemma quad_rank_one_all (w u : Fin 6 → ℂ) :
    0 ≤ (Finset.univ.sum fun j : Fin 6 =>
      (3 * Complex.normSq (w j) + Complex.normSq (w (j - 1)) +
        Complex.normSq (w (j - 2)) + Complex.normSq (w (j - 3))) * Complex.normSq (u j))
      - Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * w j)
      - (13 / 24 : ℝ) * Complex.normSq (Finset.univ.sum fun j : Fin 6 =>
          star (u j) * omega6 ^ (j : ℕ) * w j) := by
  let wt : ℝ → Fin 6 → ℂ := fun t j => if w j = 0 then (t : ℂ) else w j
  let g : ℝ → ℝ := fun t =>
    (Finset.univ.sum fun j : Fin 6 =>
      (3 * Complex.normSq (wt t j) + Complex.normSq (wt t (j - 1)) +
        Complex.normSq (wt t (j - 2)) + Complex.normSq (wt t (j - 3))) * Complex.normSq (u j))
      - Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * wt t j)
      - (13 / 24 : ℝ) * Complex.normSq (Finset.univ.sum fun j : Fin 6 =>
          star (u j) * omega6 ^ (j : ℕ) * wt t j)
  have hwt_cont : ∀ j : Fin 6, Continuous (fun t : ℝ => wt t j) := fun j => by
    dsimp only [wt]
    split_ifs
    · exact Complex.continuous_ofReal
    · exact continuous_const
  have hg_cont : Continuous g := by
    have hns : ∀ j : Fin 6, Continuous (fun t : ℝ => Complex.normSq (wt t j)) := fun j =>
      Complex.continuous_normSq.comp (hwt_cont j)
    refine Continuous.sub (Continuous.sub ?_ ?_) ?_
    · refine continuous_finset_sum _ fun j _ => Continuous.mul ?_ continuous_const
      exact (((hns j).const_mul 3).add (hns (j - 1))).add (hns (j - 2)) |>.add (hns (j - 3))
    · exact Complex.continuous_normSq.comp
        (continuous_finset_sum _ fun j _ => continuous_const.mul (hwt_cont j))
    · exact continuous_const.mul (Complex.continuous_normSq.comp
        (continuous_finset_sum _ fun j _ => continuous_const.mul (hwt_cont j)))
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : ∀ j : Fin 6, wt t j ≠ 0 := fun j => by
      dsimp only [wt]
      split_ifs with h
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      · exact h
    exact quad_rank_one_pos (wt t) u hne
  have hg0 : 0 ≤ g 0 := ge_of_tendsto hlim hpos
  have hwt0 : ∀ j : Fin 6, wt 0 j = w j := fun j => by
    dsimp only [wt]; split_ifs with h <;> simp [h]
  simpa only [g, hwt0] using hg0

private lemma shift6_pow_entry (i : ℕ) (a b : Fin 6) :
    ((Matrix.of fun r c : Fin 6 => if r = c + 1 then (1 : ℂ) else 0) ^ i) a b =
      if a = b + Fin.ofNat 6 i then 1 else 0 := by
  induction i generalizing a b with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Matrix.of_apply]
    rw [Finset.sum_eq_single (b + 1)]
    · simp only [↓reduceIte, mul_one]
      have hadd : b + 1 + Fin.ofNat 6 k = b + Fin.ofNat 6 (k + 1) := by
        ext
        simp only [Fin.val_add, Fin.val_one, Fin.val_ofNat]
        omega
      rw [hadd]
    · intro c _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma diag_shift_conj (X : Matrix (Fin 6) (Fin 6) ℂ) (i : ℕ) (a : Fin 6) :
    (((Matrix.of fun r c : Fin 6 => if r = c + 1 then (1 : ℂ) else 0) ^ i) * X *
      Matrix.conjTranspose ((Matrix.of fun r c : Fin 6 => if r = c + 1 then (1 : ℂ) else 0) ^ i)) a a =
      X (a - Fin.ofNat 6 i) (a - Fin.ofNat 6 i) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ c : Fin 6,
      (((Matrix.of fun r c : Fin 6 => if r = c + 1 then (1 : ℂ) else 0) ^ i) * X) a c =
        X (a - Fin.ofNat 6 i) c := fun c => by
    rw [Matrix.mul_apply]
    simp_rw [shift6_pow_entry]
    rw [Finset.sum_eq_single (a - Fin.ofNat 6 i)]
    · simp
    · intro k _ hne
      have : a ≠ k + Fin.ofNat 6 i := fun heq => hne (by rw [heq, add_sub_cancel_right])
      simp only [this, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, Matrix.conjTranspose_apply, shift6_pow_entry]
  rw [Finset.sum_eq_single (a - Fin.ofNat 6 i)]
  · simp
  · intro k _ hne
    have : a ≠ k + Fin.ofNat 6 i := fun heq => hne (by rw [heq, add_sub_cancel_right])
    simp only [this, ↓reduceIte, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rank_one_map_psd (w : Fin 6 → ℂ) :
    letI : PartialOrder ℂ := Complex.partialOrder
    let shift : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun i j => if i = j + 1 then 1 else 0
    let diagonalPart (X : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.diagonal fun i => X i i
    let tau (X : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
      ((6 : ℂ) - (3 : ℂ)) • diagonalPart X +
        Finset.sum (Finset.Icc 1 3) (fun i =>
          diagonalPart ((shift ^ i) * X * Matrix.conjTranspose (shift ^ i))) - X
    let fourier (r : ℕ) (j : Fin 6) : ℂ :=
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((j : ℕ) : ℂ) / 3) /
        (Real.sqrt (6 : ℝ) : ℂ)
    let v (j : Fin 6) : ℂ := (1 : ℂ) * fourier 1 j + (0 : ℂ) * fourier 2 j
    let hadamard (X : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.hadamard (Matrix.vecMulVec v (star v)) X
    let X : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecMulVec w (star w)
    (tau X - ((13 / 4 : ℝ) : ℂ) • hadamard X).PosSemidef := by
  letI : PartialOrder ℂ := Complex.partialOrder
  dsimp only
  set shift : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => if i = j + 1 then 1 else 0
  set v : Fin 6 → ℂ := fun j =>
    (1 : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) * ((j : ℕ) : ℂ) / 3) /
      (Real.sqrt (6 : ℝ) : ℂ)) +
    (0 : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 : ℕ) * ((j : ℕ) : ℂ) / 3) /
      (Real.sqrt (6 : ℝ) : ℂ))
  set X : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecMulVec w (star w)
  have hv : ∀ j : Fin 6, v j = omega6 ^ (j : ℕ) / (Real.sqrt (6 : ℝ) : ℂ) := fun j => by
    simp only [v, one_mul, zero_mul, add_zero, omega6_pow_eq]
  have hX_diag : ∀ a : Fin 6, X a a = (Complex.normSq (w a) : ℂ) := fun a => by
    simp only [X, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, star_sub, star_add, star_mul', star_sum, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, shift, diag_shift_conj, hX_diag, Complex.conj_ofReal,
        Complex.mul_conj, X, Pi.star_apply, Complex.star_def, Complex.conj_conj]
      have hv_ns : starRingEnd ℂ (v i) * v i = (Complex.normSq (v i) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [hv_ns]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero, zero_sub,
        X, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_conj, map_mul,
        map_neg, map_zero, zero_mul]
      ring
  · intro u
    have hquad_val :
        star u ⬝ᵥ
          ((((6 : ℂ) - (3 : ℂ)) • Matrix.diagonal (fun i => X i i) +
              Finset.sum (Finset.Icc 1 3) (fun i : ℕ =>
                Matrix.diagonal fun a : Fin 6 => ((shift ^ i) * X * Matrix.conjTranspose (shift ^ i)) a a) -
              X) - ((13 / 4 : ℝ) : ℂ) • Matrix.hadamard (Matrix.vecMulVec v (star v)) X).mulVec u =
        (((Finset.univ.sum fun j : Fin 6 =>
            (3 * Complex.normSq (w j) + Complex.normSq (w (j - 1)) +
              Complex.normSq (w (j - 2)) + Complex.normSq (w (j - 3))) * Complex.normSq (u j))
          - Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * w j)
          - (13 / 24 : ℝ) * Complex.normSq (Finset.univ.sum fun j : Fin 6 =>
              star (u j) * omega6 ^ (j : ℕ) * w j) : ℝ) : ℂ) := by
      have hdiag_dot : ∀ f : Fin 6 → ℂ,
          star u ⬝ᵥ (Matrix.diagonal f).mulVec u =
            Finset.univ.sum fun j : Fin 6 => f j * (Complex.normSq (u j) : ℂ) := fun f => by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show starRingEnd ℂ (u j) * (f j * u j) = f j * (u j * starRingEnd ℂ (u j)) by ring,
          Complex.mul_conj]
      have hX_dot : star u ⬝ᵥ X.mulVec u =
          ((Complex.normSq (Finset.univ.sum fun j : Fin 6 => star (u j) * w j) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, X, Matrix.vecMulVec_apply, Pi.star_apply]
        have hfact : (Finset.univ.sum fun i : Fin 6 =>
            star (u i) * Finset.univ.sum fun j : Fin 6 => w i * star (w j) * u j) =
            (Finset.univ.sum fun i : Fin 6 => star (u i) * w i) *
            star (Finset.univ.sum fun j : Fin 6 => star (u j) * w j) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_mul', star_star]; ring
        rw [hfact, Complex.star_def, Complex.mul_conj]
      have hH_dot : star u ⬝ᵥ (Matrix.hadamard (Matrix.vecMulVec v (star v)) X).mulVec u =
          ((1 / 6 : ℝ) : ℂ) *
            ((Complex.normSq (Finset.univ.sum fun j : Fin 6 =>
              star (u j) * omega6 ^ (j : ℕ) * w j) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
          X, Pi.star_apply, hv]
        have h6 : ((Real.sqrt (6 : ℝ) : ℂ) * (Real.sqrt (6 : ℝ) : ℂ)) = (6 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hfact : (Finset.univ.sum fun i : Fin 6 =>
            star (u i) * Finset.univ.sum fun j : Fin 6 =>
              (omega6 ^ (i : ℕ) / (Real.sqrt (6 : ℝ) : ℂ) *
                star (omega6 ^ (j : ℕ) / (Real.sqrt (6 : ℝ) : ℂ))) *
              (w i * star (w j)) * u j) =
            (1 / (6 : ℂ)) *
              ((Finset.univ.sum fun i : Fin 6 => star (u i) * omega6 ^ (i : ℕ) * w i) *
                star (Finset.univ.sum fun j : Fin 6 => star (u j) * omega6 ^ (j : ℕ) * w j)) := by
          rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
          have hsq : (Real.sqrt (6 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          rw [← h6]; field_simp [hsq]
        rw [hfact, Complex.star_def, Complex.mul_conj]
        push_cast; ring
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hIcc, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
        hdiag_dot, shift, diag_shift_conj, hX_diag, hX_dot, hH_dot]
      have hf1 : Fin.ofNat 6 1 = (1 : Fin 6) := rfl
      have hf2 : Fin.ofNat 6 2 = (2 : Fin 6) := rfl
      have hf3 : Fin.ofNat 6 3 = (3 : Fin 6) := rfl
      simp only [hf1, hf2, hf3]
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      · push_cast; ring
    rw [hquad_val]
    exact Complex.le_def.mpr ⟨by simpa using quad_rank_one_all w u, by simp⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  letI : PartialOrder ℂ := Complex.partialOrder
  intro h
  unfold wishpool_target_prop at h
  have h63 := h 6 3 (by norm_num) (by norm_num) (by decide) 1 0
    (by simp) (Or.inr rfl)
  dsimp only at h63
  have hle : (13 / 4 : ℝ) ≤ ((6 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) := by
    apply h63.2
    refine ⟨by norm_num, fun X hX => ?_⟩
    set hH := hX.isHermitian
    set U : Matrix (Fin 6) (Fin 6) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 6) (Fin 6) ℂ)
    set w : Fin 6 → Fin 6 → ℂ := fun r i =>
      ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * U i r
    have hX_decomp : X = Finset.univ.sum fun r : Fin 6 => Matrix.vecMulVec (w r) (star (w r)) := by
      have hspec := hH.spectral_theorem
      ext i j
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, w, U]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hev : 0 ≤ hH.eigenvalues r := hX.eigenvalues_nonneg r
        have hsq : ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
            ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) = ((hH.eigenvalues r : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hev]
        rw [← hsq]; ring
      · intro k _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    let S : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun r c => if r = c + 1 then 1 else 0
    let v : Fin 6 → ℂ := fun j =>
      1 * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) * ((j : ℕ) : ℂ) / 3) /
        (Real.sqrt (6 : ℝ) : ℂ)) +
      0 * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 : ℕ) * ((j : ℕ) : ℂ) / 3) /
        (Real.sqrt (6 : ℝ) : ℂ))
    let Phi : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun Y =>
      (((6 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) • Matrix.diagonal (fun i => Y i i) +
        (Finset.sum (Finset.Icc 1 3) fun i =>
          Matrix.diagonal (fun a => (S ^ i * Y * Matrix.conjTranspose (S ^ i)) a a)) -
        Y - ((13 / 4 : ℝ) : ℂ) • Matrix.hadamard (Matrix.vecMulVec v (star v)) Y
    change (Phi X).PosSemidef
    have hPhi_sum : Phi X = Finset.univ.sum fun r : Fin 6 => Phi (Matrix.vecMulVec (w r) (star (w r))) := by
      rw [hX_decomp]
      ext a b
      simp only [Phi, S, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.sum_apply, Matrix.hadamard_apply, smul_eq_mul,
        diag_shift_conj]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1; congr 1
        rw [Finset.sum_comm]
      · simp only [hab, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero, zero_sub,
          Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hPhi_sum, Fin.sum_univ_six]
    have hadd : ∀ A B : Matrix (Fin 6) (Fin 6) ℂ, A.PosSemidef → B.PosSemidef → (A + B).PosSemidef := by
      intro A B hA hB
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hB ⊢
      refine ⟨hA.1.add hB.1, fun u => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]
      have ha := Complex.le_def.mp (hA.2 u)
      have hb := Complex.le_def.mp (hB.2 u)
      simp only [Complex.zero_re, Complex.zero_im] at ha hb
      exact Complex.le_def.mpr ⟨by simp; linarith [ha.1, hb.1], by simp [ha.2.symm, hb.2.symm]⟩
    exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
      (rank_one_map_psd (w 0)) (rank_one_map_psd (w 1)))
      (rank_one_map_psd (w 2))) (rank_one_map_psd (w 3)))
      (rank_one_map_psd (w 4))) (rank_one_map_psd (w 5))
  norm_num at hle

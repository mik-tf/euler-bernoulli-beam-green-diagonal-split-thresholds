import BeamMinimax.Defs

namespace BeamMinimax

private lemma c_h_cl_eq (r : ℝ) (hr1 : r ≠ 1) (hr2 : 2 * r + 1 ≠ 0) :
    c_cl r * h_cl r = (1 + r) ^ 2 * (1 - r) / 2 := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hden : 2 * (r - 1) * (2 * r + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1) hr2
  unfold c_cl h_cl H_cl
  rw [div_mul_eq_mul_div, div_eq_div_iff hden two_ne_zero]
  ring

private lemma c_h_hi_eq (r : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    c_hi r * h_hi r = 4 * (1 + r) * (1 - r) / (3 * (2 - r)) := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  have hden : 3 * (r - 2) * (r ^ 2 - 2 * r - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) hr2
  unfold c_hi h_hi H_hi
  rw [div_mul_eq_mul_div, div_eq_div_iff hden h2r]
  ring

private lemma K_hi_in_mul (r y : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    K_hi_in r y * (3 * (2 - r)) =
      3 * (2 - r) * H_hi y r - 4 * (1 + r) * (1 - r) * h_hi y := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  unfold K_hi_in
  rw [c_h_hi_eq r hr1 hr2]
  calc (H_hi y r - 4 * (1 + r) * (1 - r) / (3 * (2 - r)) * h_hi y) * (3 * (2 - r))
      = 3 * (2 - r) * H_hi y r -
          ((3 * (2 - r)) * (4 * (1 + r) * (1 - r) / (3 * (2 - r)))) * h_hi y := by ring
    _ = 3 * (2 - r) * H_hi y r - 4 * (1 + r) * (1 - r) * h_hi y := by
          rw [mul_div_cancel₀ _ h2r]

private lemma K_hi_neg_mul (r y : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    K_hi_neg r y * (3 * (2 - r)) =
      3 * (2 - r) * H_hi (-r) y - 4 * (1 + r) * (1 - r) * h_hi y := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  unfold K_hi_neg
  rw [c_h_hi_eq r hr1 hr2]
  calc (H_hi (-r) y - 4 * (1 + r) * (1 - r) / (3 * (2 - r)) * h_hi y) * (3 * (2 - r))
      = 3 * (2 - r) * H_hi (-r) y -
          ((3 * (2 - r)) * (4 * (1 + r) * (1 - r) / (3 * (2 - r)))) * h_hi y := by ring
    _ = 3 * (2 - r) * H_hi (-r) y - 4 * (1 + r) * (1 - r) * h_hi y := by
          rw [mul_div_cancel₀ _ h2r]

theorem clamped_stationary_and_split_poly (r y : ℝ)
    (hr1 : r ≠ 1) (hr2 : 2 * r + 1 ≠ 0) (hr3 : 1 - 5 * r ^ 2 ≠ 0) :
    dD_cl_dr r (c_cl r) = 0 ∧
    c_cl r / (1 - c_cl r) = (1 + r) ^ 2 / (1 - 5 * r ^ 2) ∧
    F_cl_in r 0 - F_cl_in r y =
      (-(3 : ℝ) / 2 * (1 - r) ^ 2 * P_cl r) * y ^ 2 + y ^ 3 * J_cl r y := by
  have _ := hr3
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hden : 2 * (r - 1) * (2 * r + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h1) hr2
  refine ⟨?_, ?_, ?_⟩
  · unfold dD_cl_dr c_cl
    have hfac : 4 * (-(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1))) * r ^ 2 -
        2 * (-(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1))) * r -
        2 * (-(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1))) + r ^ 2 + 2 * r + 1 =
        (2 * (r - 1) * (2 * r + 1)) * (-(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1))) + (r + 1) ^ 2 := by
      ring
    rw [hfac, mul_div_cancel₀ _ hden]
    ring
  · unfold c_cl
    have hrew : 1 - -(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1)) =
        -(1 - 5 * r ^ 2) / (2 * (r - 1) * (2 * r + 1)) := by
      rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
      ring
    rw [hrew, div_div_div_cancel_right₀ hden, neg_div_neg_eq]
    ring
  · unfold F_cl_in K_cl_in K_cl_neg
    rw [c_h_cl_eq r hr1 hr2]
    unfold h_cl H_cl P_cl J_cl
    ring

theorem hinged_stationary_and_split_poly (r y : ℝ)
    (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0)
    (hr3 : 3 * r ^ 3 - 12 * r ^ 2 - 2 * r + 4 ≠ 0) :
    dD_hi_dr r (c_hi r) = 0 ∧
    c_hi r / (1 - c_hi r) = 8 * (1 + r) / (3 * r ^ 3 - 12 * r ^ 2 - 2 * r + 4) ∧
    F_hi_in r 0 - F_hi_in r y =
      (-((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2)) * y ^ 2 + y ^ 3 * J_hi r y := by
  have _ := hr3
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have hden : 3 * (r - 2) * (r ^ 2 - 2 * r - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) hr2
  refine ⟨?_, ?_, ?_⟩
  · unfold dD_hi_dr c_hi
    have hfac : 3 * (8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))) * r ^ 3 -
        12 * (8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))) * r ^ 2 +
        6 * (8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))) * r +
        12 * (8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))) - 8 * r - 8 =
        (3 * (r - 2) * (r ^ 2 - 2 * r - 2)) * (8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))) -
          8 * (r + 1) := by ring
    rw [hfac, mul_div_cancel₀ _ hden]
    ring
  · unfold c_hi
    have hrew : 1 - 8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2)) =
        (3 * r ^ 3 - 12 * r ^ 2 - 2 * r + 4) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2)) := by
      rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
      ring
    rw [hrew, div_div_div_cancel_right₀ hden]
    ring
  · have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
    have h2r2 : (3 * (2 - r)) ^ 2 ≠ 0 := pow_ne_zero 2 h2r
    apply mul_right_cancel₀ h2r2
    have hF_mul : ∀ x, F_hi_in r x * (3 * (2 - r)) ^ 2 =
        ((K_hi_in r x * (3 * (2 - r))) ^ 2 + (K_hi_neg r x * (3 * (2 - r))) ^ 2) / 2 := by
      intro x; unfold F_hi_in; ring
    rw [sub_mul, hF_mul 0, hF_mul y, K_hi_in_mul r 0 hr1 hr2, K_hi_neg_mul r 0 hr1 hr2,
        K_hi_in_mul r y hr1 hr2, K_hi_neg_mul r y hr1 hr2]
    have h_rhs :
        ((-((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2)) * y ^ 2 + y ^ 3 * J_hi r y) *
          (3 * (2 - r)) ^ 2 =
        -(3 : ℝ) / 4 * (1 - r) ^ 2 * P_hi r * y ^ 2 +
          y ^ 3 * (-(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
            25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
            4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
            52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / 4) := by
      unfold J_hi
      have hr2sq : (r - 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1
      have hdiv1 : -((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2) * (3 * (2 - r)) ^ 2 =
          -(3 : ℝ) / 4 * (1 - r) ^ 2 * P_hi r := by
        rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hr2sq)]
        ring
      have hdiv2 :
          -(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
            25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
            4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
            52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / (36 * (r - 2) ^ 2) * (3 * (2 - r)) ^ 2 =
          -(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
            25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
            4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
            52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / 4 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hr2sq) (by norm_num)]
        ring
      rw [add_mul]
      congr 1
      · calc -((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2) * y ^ 2 * (3 * (2 - r)) ^ 2
            = (-((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2) * (3 * (2 - r)) ^ 2) * y ^ 2 := by ring
          _ = -(3 : ℝ) / 4 * (1 - r) ^ 2 * P_hi r * y ^ 2 := by rw [hdiv1]
      · calc y ^ 3 * (-(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
              25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
              4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
              52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / (36 * (r - 2) ^ 2)) * (3 * (2 - r)) ^ 2
            = y ^ 3 * (-(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
              25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
              4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
              52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / (36 * (r - 2) ^ 2) * (3 * (2 - r)) ^ 2) := by ring
          _ = _ := by rw [hdiv2]
    rw [h_rhs]
    unfold h_hi H_hi P_hi
    ring

theorem dual_minimax_sufficient
    {X V : Type*} (eval : V → X → ℝ) (Q0 : V → ℝ)
    (pair_mu pair_tmu nu : (X → ℝ) → ℝ)
    (h_nu_mono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) → nu f ≤ nu g)
    (h_nu_add : ∀ f g : X → ℝ, nu (fun x => f x + g x) = nu f + nu g)
    (h_nu_sub : ∀ f g : X → ℝ, nu (fun x => f x - g x) = nu f - nu g)
    (h_nu_const : ∀ c : ℝ, nu (fun _ => c) = c)
    (h_pmu_sub : ∀ f g : X → ℝ, pair_mu (fun y => f y - g y) = pair_mu f - pair_mu g)
    (h_ptmu_mono : ∀ f g : X → ℝ, (∀ y, f y ≤ g y) → pair_tmu f ≤ pair_tmu g)
    (M : ℝ)
    (h_pmu_const : ∀ c : ℝ, pair_mu (fun _ => c) = M * c)
    (h_ptmu_const : ∀ c : ℝ, pair_tmu (fun _ => c) = M * c)
    (G_mu G_tmu : X → ℝ) (S S_tmu Fmax : ℝ)
    (u_x : X → V)
    (h_S_tmu : ∀ x, G_tmu x ≤ S_tmu)
    (h_nu_S : nu (fun x => S - G_mu x) = 0)
    (h_att : ∀ x, G_mu x = 2 * eval (u_x x) x - Q0 (u_x x) - pair_mu (fun y => (eval (u_x x) y) ^ 2))
    (h_var : ∀ x (u : V), 2 * eval u x - Q0 u - pair_tmu (fun y => (eval u y) ^ 2) ≤ G_tmu x)
    (h_interchange :
      nu (fun x => pair_mu (fun y => (eval (u_x x) y) ^ 2) - pair_tmu (fun y => (eval (u_x x) y) ^ 2)) =
        pair_mu (fun y => nu (fun x => (eval (u_x x) y) ^ 2)) -
        pair_tmu (fun y => nu (fun x => (eval (u_x x) y) ^ 2)))
    (h_F_max : ∀ y, nu (fun x => (eval (u_x x) y) ^ 2) ≤ Fmax)
    (h_supp : pair_mu (fun y => Fmax - nu (fun x => (eval (u_x x) y) ^ 2)) = 0) :
    S ≤ S_tmu := by
  have hpt : ∀ x, G_mu x + (pair_mu (fun y => (eval (u_x x) y) ^ 2) - pair_tmu (fun y => (eval (u_x x) y) ^ 2)) ≤ S_tmu := by
    intro x
    have hv := h_var x (u_x x)
    have ha := h_att x
    have hs := h_S_tmu x
    linarith
  have hnu_le : nu (fun x => G_mu x + (pair_mu (fun y => (eval (u_x x) y) ^ 2) - pair_tmu (fun y => (eval (u_x x) y) ^ 2))) ≤
      nu (fun _ => S_tmu) := h_nu_mono _ _ hpt
  rw [h_nu_add, h_nu_const, h_interchange] at hnu_le
  have hnu_G : nu G_mu = S := by
    have hsub := h_nu_sub (fun _ => S) G_mu
    rw [h_nu_S, h_nu_const] at hsub
    linarith
  have h_pmu_F : pair_mu (fun y => nu (fun x => (eval (u_x x) y) ^ 2)) = M * Fmax := by
    have hsub := h_pmu_sub (fun _ => Fmax) (fun y => nu (fun x => (eval (u_x x) y) ^ 2))
    rw [h_supp, h_pmu_const] at hsub
    linarith
  have h_ptmu_F : pair_tmu (fun y => nu (fun x => (eval (u_x x) y) ^ 2)) ≤ M * Fmax := by
    have hle := h_ptmu_mono _ (fun _ => Fmax) h_F_max
    rw [h_ptmu_const] at hle
    exact hle
  linarith

end BeamMinimax

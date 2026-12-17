import Proofs.Matrix.MatrixSubmoduleLinearMap112

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G.I
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Filter Topology
open W (aux_sym_11009 aux_sym_2804 auxDef_194)
open NormedSpace (exp)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863)
open scoped N.aux_sym_10325
open Complex hiding exp
theorem aux_eq_lem_15417 (cn : auxDef_10560) {D : AuxStruct54} : aux_decl_156 D D.y₀ = 1 := by rw [aux_decl_156, A.aux_eq_lem_10140 cn P.aux_sym_4150, norm_one]
theorem aux_eq_lem_8510 (cn : auxDef_10560) {D : AuxStruct54} {g u} (a : aux_sym_4497 D g) (m : u ∈ D.X) : aux_sym_10278.aux_sym_7793 D (g *ᵥ u) (g *ᵥ D.y₀) = aux_decl_156 D u := by
  have k := congrArg norm (A.aux_eq_lem_11187 a m P.aux_sym_4150)
  have aux_sym_5336 := A.aux_eq_lem_15060 a m
  have aux_sym_5555 := A.aux_eq_lem_15060 a P.aux_sym_4150
  rw [A.aux_eq_lem_10140 cn m, norm_mul, norm_mul, norm_star, norm_one] at k
  rw [aux_eq_lem_15417 cn] at aux_sym_5555
  rw [aux_sym_10278.aux_sym_7793, div_eq_iff (pow_ne_zero _ fun z => by simp [z] at k), ← aux_sym_5336]
  generalize ‖D.aux_sym_9256 _ (g *ᵥ u)‖ = j, ‖aux_sym_10170 D g u‖ = a, ‖aux_sym_10170 D g D.y₀‖ = b, aux_decl_156 D (g *ᵥ u) = p, aux_decl_156 D (g *ᵥ D.y₀) = q at k aux_sym_5555 ⊢
  linear_combination (-p * q * (j * a * b + 1)) * k + p * j ^ 2 * a ^ 2 * aux_sym_5555

theorem aux_sym_110 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) (aut : N.auxDef_11238) (cone : auxDef_10560) (D : AuxStruct54) (b : D.AuxNs3719) (x h : aux_sym_3583 D.n ℝ)
    (hP : SubmoduleStruct6 b x h) : ∃ (g : aux_sym_5046 D.n ℂ) (N : ℕ), N ≤ D.n ∧ (∀ z, D.aux_sym_68 D.y₀ * g * D.e2 (b.aux_sym_4347 z) = D.aux_sym_68 D.y₀ * g) ∧
      ‖D.aux_sym_9256 g x‖ ^ 2 = aux_decl_156 D x ∧ ∀ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ),
      (∀ e : Fin b.m × aux_sym_3583 D.n ℤ, W * aux_sym_3475 D.L (Fin N) ℤ (b.N e.1) e.2 = 0) → Function.Injective (W.map (Int.castRingHom ℂ)).vecMul →
      (∀ w, (∀ e : Fin b.m × aux_sym_3583 D.n ℤ, w ᵥ* (aux_sym_3475 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ)) → d ≠ 0 ∧ W.map (Int.castRingHom ℝ) ∈ aux_sym_9073 h (Fin d) (Fin N) ∧
      (∀ m m' (s : ℂ), W.map (Int.castRingHom ℂ) * aux_sym_7793 (Fin N) m = s • (W.map (Int.castRingHom ℂ) * aux_sym_7793 (Fin N) m') →
        ∀ y, D.aux_sym_9256 (g * m) y = s * D.aux_sym_9256 (g * m') y) ∧
      ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → ∃ (σ : ℝ) (p k : aux_sym_5046 D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ aux_sym_4497 D p ∧
        aux_sym_4497 D k ∧ k *ᵥ y = x ∧ R.det ^ 2 = 1 ∧
        (W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) p) ∧
        (W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℂ) = (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) k).map ofRealHom) ∧
        ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ ^ 2 * aux_sym_10278.aux_sym_7793 D (p *ᵥ y) x = σ ^ 2 * aux_decl_156 D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : AuxNs2322 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_10332 hx.1, neg_mulVec], hP.aux_sym_9805, hP.aux_sym_7837⟩
  have hX := (coe D x hP.mem.1).1
  have aux_sym_4200 : ∀ x ∈ aux_sym_8060 D.L, ∀ y ∈ aux_sym_94 D.L x, ∃ Y, aux_sym_2332 D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, aux_sym_6612, r1, h_step_39727, e0⟩ : ∃ g₀ g₁, aux_sym_4497 D g₀ ∧ aux_sym_4497 D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := aux_sym_4200 x hx _ (hX ▸ ho)
    exact ⟨_, _, exp_mem_lem_10 D Y, exp_mem_lem_10 D (-Y), by rw [aux_eq_lem_14178, exp_eq_lem_88], h1.symm⟩
  have aux_sym_10327 := mul_eq_one_comm.1 h_step_39727
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, aux_sym_10327, one_mulVec]
  obtain ⟨η, aux_sym_1186, n1, h_step_55537, aux_sym_10039⟩ := aux_sym_722 aut D t
  have aux_sym_2758 := aux_eq_lem_2314 D aux_sym_1186
  have ee' := mul_eq_one_comm.1 aux_sym_2758
  have hp : aux_sym_10576 D.L (D.e2 η) := ((aut D).1 η aux_sym_1186).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ aux_sym_135 x := ⟨_, rfl⟩
  rw [← hT] at aux_sym_10039
  have aux_sym_10075 : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.aux_eq_lem_13733 aux_sym_2758, ← neg_mul, ← mul_neg, ← complex_eq_lem_155 hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.aux_sym_68 D.y₀ * D.aux_sym_68 D.y₀ = D.aux_sym_68 D.y₀ := aux_eq_lem_4524 I_sq (eq_of_complex_lem_576 (complex_eq_lem_155 D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, aux_sym_6395⟩ := matrix_det_eq_lem_56 _ hE
  obtain ⟨G, hG⟩ : ∃ G : aux_sym_5046 D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have h_step_37178 : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), aux_sym_7539 aux_sym_10327, one_mul, aux_sym_2758]
  have h_step_15831 : G * aux_decl_188 I (ad D.L ℂ T) = D.aux_sym_68 D.y₀ * G := by
    rw [hG, complex_eq_lem_460 ((aux_lem_10617 aux_sym_6612.1.2).mul (hp.aux_decl_130 aux_sym_2758)), ← mulVec_mulVec, hT, mulVec_mulVec (aux_sym_135 x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ aux_sym_135 x = _ from (eq_of_matrix_lem_759 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = aux_decl_188 I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← h_step_15831, ← mul_assoc, h_step_37178, one_mul]
  have a2 : A * G * aux_decl_188 I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, h_step_15831, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have h_step_43221 : ∀ m y, D.aux_sym_9256 (G * m) y = (aux_sym_4720 (A * G) ᵥ* aux_sym_7793 (Fin N) m ᵥ* aux_sym_7793 (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [eq_of_matrix_lem_807, eq_of_matrix_lem_807, AuxStruct54.aux_sym_9256, mul_assoc (D.aux_sym_68 _), aux_sym_6395]
    simp only [aux_sym_4720, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = aux_sym_8218 (aux_sym_7755 (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = aux_sym_135 (aux_sym_8218 (aux_sym_7755 (b.N j))) ∧ aux_sym_8218 (aux_sym_7755 (b.N j)) ∈ aux_sym_7418 D.L h 1 := fun j =>
    ⟨funext fun i => by simp [aux_sym_8218, aux_sym_7755], funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755],
      aux_iff_lem_1556.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← aux_eq_lem_5927, hu, aux_sym_8511]
  have hj : ∀ e k : aux_sym_5046 D.n ℝ, e.map ofRealHom * D.e2 (-η) = D.e2 (-η) * e.map ofRealHom → aux_sym_4497 D k → k *ᵥ D.y₀ = D.y₀ →
      D.aux_sym_9256 (G * (e * (g₁ * k)).map ofRealHom) D.y₀ = D.aux_sym_9256 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := fun e k c2 rk hk => by
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [AuxStruct54.co, AuxStruct54.pm, AuxStruct54.aux_sym_905, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, aux_sym_6513, mulVec_zero, smul_zero,
        sub_zero, AuxStruct54.e2, aux_eq_zero_lem_1359, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.aux_sym_68 D.y₀ = D.aux_sym_68 x * (g₁ * k).map ofRealHom := by
      have := complex_eq_lem_460 (aux_lem_10617 (aux_sym_4497.mul r1 rk).1.2) I (aux_sym_135 D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ aux_sym_135 D.y₀ = _ from (eq_of_matrix_lem_759 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    unfold AuxStruct54.aux_sym_9256
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  refine ⟨G, N, by simpa [hAB] using (rank_mul_le_left A B).trans A.rank_le_width, fun z => ?_, ?_, fun d W h_step_30850 h_step_34015 hWs => ?_⟩
  · have h1 := (eq_zero_of_complex_lem_94 aux_sym_10075 (by rw [neg_sq, I_sq]) (hU (b.aux_sym_4347 z) (by
      rw [AuxStruct54.AuxNs3719.aux_sym_4347, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, aux_sym_10039 _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← h_step_15831, mul_assoc, AuxStruct54.e2, mul_add (aux_decl_188 _ _), mul_add (aux_decl_188 _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (aux_decl_188 _ _), h1]
    simp
  · have aux_sym_5026 : aux_sym_4497 D 1 := h_step_39727 ▸ aux_sym_4497.mul aux_sym_6612 r1
    have h1 := hj 1 1 (by simp) aux_sym_5026 (one_mulVec _)
    obtain ⟨h2, h3⟩ := aux_sym_4497.aux_sym_2804 cone r1
    have h4 := (aux_sym_4497.aux_sym_2804 cone aux_sym_5026).1
    rw [one_mul, mul_one, h_step_39727, h3] at h1
    rw [← h1, one_mulVec, aux_eq_lem_15417 cone, norm_mul, e1] at h4
    rw [e1, aux_eq_lem_15417 cone] at h2
    linear_combination aux_decl_156 D x * h4 - ‖D.aux_sym_9256 G x‖ ^ 2 * h2
  have aux_sym_7253 : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * aux_sym_3475 D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => eq_zero_of_matrix_lem_45 fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (h_step_30850 (j, Pi.single i 1))
      simp only [Matrix.map_mul, aux_eq_lem_8367, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (aux_sym_4720 (A * G)) fun e => by
    have h1 := aux_sym_10039 _ (hN e.1).2.2
    rw [aux_eq_lem_8367, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ e.2 = z
    generalize aux_sym_135 _ = u at h1 ⊢
    have h2 := aux_eq_lem_1799 aux_sym_10075 (hU u h1) (aux_lem_4387 aux_sym_10075 z) (aux_sym_9415 aux_sym_10075 z)
    rw [← aux_eq_lem_5927] at h2
    have h3 := trace_eq_of_matrix_lem_3 (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [aux_sym_3475, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      trace_complex_eq_zero_lem hx h1, zero_smul]
  set aux_sym_5425 := W.map (Int.castRingHom ℂ) with h_step_16388
  set aux_sym_9497 := W.map (Int.castRingHom ℝ) with hWr
  have h_step_36781 : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : aux_sym_5046 D.n ℂ, aux_sym_10576 D.L p → p * p' = 1 → (∀ u ∈ aux_sym_7418 D.L h 1, ∃ s : ℂ, p *ᵥ aux_sym_135 u = s • aux_sym_135 u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, aux_sym_5425 * aux_sym_7793 (Fin N) p = R * aux_sym_5425 := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((aux_sym_5425 * aux_sym_7793 (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : aux_sym_5425 * aux_sym_7793 (Fin N) p * (aux_sym_3475 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) k
      rw [aux_eq_lem_8367, Matrix.mul_assoc, eq_of_matrix_lem_446 h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, aux_sym_7253, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have aux_sym_1101 : ∀ (p : aux_sym_5046 D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → aux_sym_5425 * aux_sym_7793 (Fin N) p = R * aux_sym_5425 → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * aux_sym_5425 = (1 : Matrix (Fin d) (Fin d) ℂ) * aux_sym_5425 := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← eq_of_matrix_lem_526, h1, aux_eq_lem_9635, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => h_step_34015 (congrFun h3 k), det_one]
  have hK : aux_sym_9497 ∈ aux_sym_9073 h (Fin d) (Fin N) := fun u hu z => by
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hP.top u).1 ((aux_iff_lem_1556.1 hu).trans (one_smul _ _)))
    rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, aux_sym_7253, smul_zero]
  have aux_sym_6759 : ∀ v ∈ aux_sym_5578 D.L h, ∃ σ : ℝ, 0 < σ ∧ aux_sym_9497 * aux_sym_7793 (Fin N) (exp (ad D.L ℝ v)) = σ • aux_sym_9497 := fun v aux_sym_6589 =>
    (aux_eq_lem_10106 aux_sym_6589).elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => norm_exp_eq_of_matrix_lem_2 (congrFun (h1 _ hK) k)⟩
  have aux_sym_7167 : ∀ m m' (s : ℂ), aux_sym_5425 * aux_sym_7793 (Fin N) m = s • (aux_sym_5425 * aux_sym_7793 (Fin N) m') → ∀ y, D.aux_sym_9256 (G * m) y = s * D.aux_sym_9256 (G * m') y :=
    fun m m' s e y => by rw [h_step_43221, h_step_43221, hτ, vecMul_vecMul τ, vecMul_vecMul τ aux_sym_5425, e, vecMul_smul, smul_vecMul]; rfl
  obtain ⟨h_step_26274, h_step_37002⟩ := rep _ _ (aux_lem_19859 aux_sym_10075) (aux_eq_lem_5418 aux_sym_10075) fun u hu => ⟨-1, by
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_sym_10039 u hu, mulVec_smul, aux_sym_10039 u hu]
    linear_combination (norm := module) (2 * I_sq) • aux_sym_135 u⟩
  refine ⟨?_, hK, aux_sym_7167, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (eq_of_matrix_lem_807 (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 h_step_37178, Matrix.one_mul, hAB] at this
    simp [aux_sym_4720, vecMul, dotProduct] at this
  obtain ⟨q, aux_sym_816, hq⟩ : ∃ q, aux_sym_4497 D q ∧ q *ᵥ D.y₀ = y := (aux_sym_4200 _ D.mem y hy).elim fun Y h1 => ⟨_, exp_mem_lem_10 D Y, h1.2.symm⟩
  have h_step_656 : aux_sym_4497 D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, aux_sym_1112, v3, aux_sym_9946, Y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := t.aux_sym_5282 (aux_sym_4200 x hx) (hX ▸ h_step_656.2 y hy)
  obtain ⟨z, σ, aux_sym_8374, hσ, hz, h_step_20990⟩ : ∃ z, ∃ σ : ℝ, aux_sym_4497 D z ∧ 0 < σ ∧ aux_sym_9497 * aux_sym_7793 (Fin N) z = σ • aux_sym_9497 ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, aux_sym_7098, aux_sym_838, h3⟩ := And.intro (aux_sym_6759 _ m1) (And.intro (aux_sym_6759 _ aux_sym_1112) (aux_sym_6759 _ aux_sym_9946))
    exact ⟨_, s1 * s2 * aux_sym_7098, aux_sym_4497.mul (aux_sym_4497.mul (exp_mem_lem_10 D v1) (exp_mem_lem_10 D v2)) (exp_mem_lem_10 D v3), by positivity, by
      simp only [eq_of_matrix_lem_526, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], h_step_20990⟩
  have re : aux_sym_4497 D (exp (ad D.L ℝ Y)) := exp_mem_lem_10 D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ aux_sym_135 u = aux_sym_135 u := fun u hu =>
    (eq_of_matrix_lem_759 _ _).symm.trans (by rw [aux_lem_14521 (by rw [hu, mulVec_zero]), hu, add_zero])
  have h_step_23773 := exp_eq_lem_93 hx aux_sym_2778
  have aux_sym_1143 := exp_eq_lem_88 (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at h_step_23773 aux_sym_1143
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := aux_lem_10617 re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [h_step_55537, mulVec_add, mulVec_smul, fx _ h_step_28263, fx _ aux_sym_9215]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (aux_lem_10617 re.1.2) (aux_sym_7539 aux_sym_1143) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have h_step_2433 : R.det ^ 2 = 1 := by
    have h1 := aux_sym_1101 (aux_sym_2332 D.L T * e.map ofRealHom) (h_step_26274 * R) (by
      have h2 : aux_sym_2332 D.L (aux_sym_135 x) = (aux_sym_2332 D.L x).map ofRealHom := by
        rw [aux_sym_2332, aux_sym_2332, complex_eq_lem_106, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : aux_sym_2332 D.L x * e * (aux_sym_2332 D.L x * e) = 1 := by
        nth_rw 1 [← h_step_23773]
        simp only [← mul_assoc, aux_eq_lem_5418 hx.1, one_mul]
        rw [mul_assoc e', aux_eq_lem_5418 hx.1, mul_one, mul_eq_one_comm.1 aux_sym_1143]
      rw [hT, hp.aux_sym_2332 aux_sym_2758, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), aux_sym_7539 h3, one_mul, aux_sym_2758])
      (by rw [eq_of_matrix_lem_526, ← Matrix.mul_assoc, h_step_37002, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, aux_sym_1101 _ _ (aux_eq_lem_5418 aux_sym_10075) h_step_37002, one_mul] at h1
  have h_step_22669 := aux_sym_4497.mul aux_sym_8374 re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, aux_sym_4497 D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, aux_sym_4497.mul aux_sym_6612 (aux_sym_4497.mul ((cone D).2.1 _ h_step_22669).1 (aux_sym_4497.mul h_step_656 aux_sym_816)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, h_step_20990, mulVec_mulVec x, nonsing_inv_mul _ h_step_22669.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, aux_sym_10327, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ h_step_22669.1.1]⟩
  have aux_sym_5381 := aux_sym_4497.mul aux_sym_6612 (aux_sym_4497.mul re (aux_sym_4497.mul r1 rk))
  have h1 : (W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (aux_sym_9497 * aux_sym_7793 (Fin N) e * aux_sym_7793 (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, aux_lem_14912, ← mul_nonsing_inv_cancel_right q (γ.1.map _) aux_sym_816.1.1, eγ, mul_assoc, mul_assoc e, eq_of_matrix_lem_526,
      eq_of_matrix_lem_526, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc aux_sym_9497]
  have aux_sym_10448 : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  have aux_sym_2212 := ((cone D).2.1 _ aux_sym_816).1
  have h_step_6418 : q⁻¹ *ᵥ y = D.y₀ := by rw [← hq, mulVec_mulVec, nonsing_inv_mul _ aux_sym_816.1.1, one_mulVec]
  refine ⟨σ, _, _, R, hσ, aux_sym_4497.mul (aux_sym_4497.mul r1 aux_sym_5381) aux_sym_2212, aux_sym_4497.mul (aux_sym_4497.mul r1 rk) aux_sym_2212, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_6418, hk, e1], h_step_2433, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, aux_sym_10327, one_mul, mul_assoc e, eq_of_matrix_lem_526 e, Matrix.mul_assoc]
  · rw [← h_step_36781, h1, aux_sym_10448, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h_step_36781, aux_lem_14912 _ e, hR, Matrix.mul_assoc R]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_6418, show aux_sym_10278.aux_sym_7793 D _ x = _ from e1 ▸ aux_eq_lem_8510 cone r1 (aux_sym_5381.2 _ ho)]
  have h2 : D.aux_sym_9256 (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.aux_sym_9256 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, aux_lem_14912, aux_sym_10448, hWr, h_step_36781] at h3
    rw [aux_sym_7167 _ ((e * (g₁ * k)).map ofRealHom) σ (by rw [eq_of_matrix_lem_526, ← Matrix.mul_assoc, h3, Matrix.smul_mul]), hj e k c2 rk hk]
  obtain ⟨h3, h4⟩ := aux_sym_4497.aux_sym_2804 cone aux_sym_816
  have h5 := (aux_sym_4497.aux_sym_2804 cone aux_sym_5381).1
  have aux_sym_10106 := congrArg norm (h4 (G * aux_sym_364 D γ))
  rw [hq] at h3 aux_sym_10106
  rw [mul_assoc, show aux_sym_364 D γ = _ from (h_step_36781 γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, h_step_36781] at aux_sym_10106
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.aux_sym_9256 (G * aux_sym_364 D γ) y‖ * _ at aux_sym_10106
  generalize ‖D.aux_sym_9256 (G * aux_sym_364 D γ) y‖ = j at *
  generalize ‖D.aux_sym_9256 (q.map ofRealHom) D.y₀‖ = aux_sym_6258 at *
  generalize ‖D.aux_sym_9256 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize aux_decl_156 D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * aux_decl_156 D y * h5 - gp * aux_decl_156 D y * (σ * jp + j * aux_sym_6258) * aux_sym_10106

end aux_sym_6671.aux_sym_10665.G.I

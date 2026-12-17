import Proofs.NumberField.NumberFieldPlaceFinrankLe99
import Proofs.NumberField.NumberFieldPlacePolyEq15
import Proofs.Matrix.MatrixFinsetSumEq8
import Proofs.Matrix.MatrixSubmoduleLinearMap96

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix NumberField aux_sym_6671.L aux_sym_6671.E.AuxNs2752
open W (auxDef_194 auxDef_2239)
open NormedSpace (exp)
variable {D : AuxStruct54}

theorem aux_lt_lem_751 {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i :=
  ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    exact ⟨(f i).num * k, by rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩⟩
theorem aux_decl_54 {R : Type} [CommRing R] {q : R} {ε : Rˣ} (h : q ∣ ε - 1) (k : ℤ) : q ∣ (ε ^ k : Rˣ) - 1 := by
  have e : Units.map (Ideal.Quotient.mk (Ideal.span {q})).toMonoidHom ε = 1 :=
    Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h))
  have e2 := congrArg Units.val ((map_zpow _ ε k).trans ((congrArg (· ^ k) e).trans (one_zpow k)))
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e2)
theorem sum_lem_90 {π : Fin 5 → aux_sym_5046 D.n ℝ} {h : aux_sym_3583 D.n ℝ} (s : ∑ a, π a = 1)
    (p : ∀ a, ad D.L ℝ h * π a = wt a • π a ∧ π a * ad D.L ℝ h = wt a • π a) {T T' : aux_sym_5046 D.n ℝ} (m : T ∈ aux_decl_138 D.L ℝ) (i : T' * T = 1) :
    aux_sym_10665.aux_sym_4497 D (∑ a, π a * (T ^ 2) ^ wt a) := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 D.mem) (aux_eq_lem_3831 m)
  have l1 : c.F (fun t => Real.log (t * t)) ∈ aux_decl_138 D.L ℝ := aux_sym_3892.2 fun x => c.aux_sym_8248 c (φ := id) (fun a _ v e => by
    rw [mulVec_mulVec, aux_sym_3892.1 m, ← mulVec_mulVec, e, mulVec_smul, id]) _
  have aux_sym_1247 : exp (c.F fun t => Real.log (t * t)) = T ^ 2 := (c.exp _).trans ((c.ext (Real.exp ∘ fun t => Real.log (t * t)) (id * id) fun a ha => by exact Real.exp_log (x := a * a) (mul_self_pos.2
    fun z => by
      obtain ⟨v, v0, e⟩ := c.aux_sym_7358 a ha
      exact v0 (by rw [← one_mulVec v, ← i, ← mulVec_mulVec, e, z, zero_smul, mulVec_zero]))).trans (by rw [map_mul, c.id, sq]))
  generalize c.F (fun t => Real.log (t * t)) = l at l1 aux_sym_1247
  have k : ∀ a, π a * (T ^ 2) ^ wt a = exp (l * ad D.L ℝ h) * π a := fun a => ext_iff_mulVec.2 fun y => by
    have e : ∀ v, π a *ᵥ (wt a • l) *ᵥ v = (l * ad D.L ℝ h) *ᵥ π a *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, (p a).1, mul_smul_comm, mul_smul_comm, eq_of_sum_lem_37 s p (aux_sym_3892.1 l1 h)]
    have := aux_sym_2902.aux_sym_8566.aux_eq_lem_8174 (V := ⊤) (A := wt a • l) (y := y) (fun _ _ => trivial) trivial (fun v _ => e v) (e y)
    rwa [mulVec_sub, sub_left_inj, Matrix.exp_zsmul, aux_sym_1247, mulVec_mulVec, mulVec_mulVec] at this
  simp only [k]
  rw [← Finset.mul_sum, s, mul_one, ← aux_eq_lem_2242 l1]
  exact exp_mem_lem_10 D _

theorem aux_lem_26704 (s : auxDef_194 D) (b : aux_sym_6058 D) {a : D.AuxNs3719} (g : H.AuxNs427 a) {P : ℕ} (P0 : 0 < P) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → aux_sym_5527 D.n) (η : ι → aux_sym_5046 D.n ℚ) (c : ι → ℚ), (∀ i, γ i ∈ D.aux_sym_5807 3 ∧ 0 ≤ c i ∧ η i ∈ auxDef_2239 D ∧
      ∀ j, aux_sym_5088 (γ i ^ P) *ᵥ aux_sym_7755 (a.N j) = η i *ᵥ aux_sym_7755 (a.N j)) ∧ ∑ i, (c i : ℝ) ≤ δ ∧ ∑ i, c i • η i = 1 ∧
        ∀ ω ∈ auxDef_2239 D, ∃ r : ι → ℚ, ∑ i, r i • η i = ω := by
  obtain ⟨K, _, _, _, ρ, h1, hρ⟩ := number_field_finrank_iff_lem_2 s b
  obtain ⟨π, h, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_5438 g
  have cm : ∀ x a, π a * ρ x = ρ x * π a := fun x => eq_of_sum_lem_37 p2 aux_sym_2364 ((hρ _).2 ⟨x, rfl⟩ h)
  obtain ⟨G, hG⟩ : ∃ G : K → aux_sym_5046 D.n ℚ, ∀ x, G x = ∑ a, π a * ρ ((x ^ 2) ^ wt a) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ x b y, G x * (π b * ρ y) = π b * ρ ((x ^ 2) ^ wt b * y) := fun x b y => by
    rw [hG, Finset.sum_mul, Finset.sum_eq_single b (fun a _ n => by rw [cm, mul_assoc, ← mul_assoc (π a), aux_sym_838, if_neg n, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), cm, mul_assoc, ← mul_assoc (π b), aux_sym_838, if_pos rfl, ← mul_assoc, ← cm, mul_assoc, map_mul]
  have g2 : ∀ x, x ≠ 0 → G x * G x⁻¹ = 1 := fun x n => by
    rw [hG x⁻¹, Finset.mul_sum, ← p2]
    exact Finset.sum_congr rfl fun a _ => by rw [g1, ← mul_zpow, ← mul_pow, mul_inv_cancel₀ n, one_pow, _root_.one_zpow, map_one, mul_one]
  have aux_sym_8244 : ∀ x (k : ℕ), G x ^ k * π 4 = π 4 * ρ ((x ^ 2) ^ (2 * k)) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, g1, show wt 4 = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add, mul_add_one, add_comm]
  let φ : aux_sym_5046 D.n ℚ →+* aux_sym_5046 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have aux_sym_10718 : ∀ x, x ≠ 0 → aux_sym_10665.aux_sym_4497 D (φ (G x)) := fun x n => by
    have aux_sym_1850 : ∀ y, (φ.comp ρ) y⁻¹ = ((φ.comp ρ) y)⁻¹ := fun y => by
      rcases eq_or_ne y 0 with rfl | n
      · rw [_root_.inv_zero, map_zero, Matrix.inv_zero]
      · exact (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel₀ n, map_one])).symm
    have := sum_lem_90 (π := fun a => φ (π a)) (h := aux_sym_8218 h) (T := (φ.comp ρ) x) (T' := (φ.comp ρ) x⁻¹) (by rw [← map_sum, p2, map_one])
      (fun a => by
        rw [show ad D.L ℝ (aux_sym_8218 h) = φ (ad D.L ℚ h) from aux_eq_lem_11692 h, ← map_mul, ← map_mul, (aux_sym_2364 a).1, (aux_sym_2364 a).2, map_zsmul]
        exact ⟨rfl, rfl⟩) (aux_mem_lem_1184 (aux_sym_3892.2 ((hρ _).2 ⟨x, rfl⟩))) (by rw [← map_mul, inv_mul_cancel₀ n, map_one])
    simp only [← map_pow, ← map_zpow' _ aux_sym_1850] at this
    simp only [hG, map_sum, map_mul]
    exact this
  let ψ : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨d, d0, hd⟩ := aux_lt_lem_751 fun p : (Fin 5 × _) × Fin D.n × Fin D.n => (π p.1.1 * ρ (RingOfIntegers.basis K p.1.2)) p.2.1 p.2.2
  have aux_sym_7635 : ∀ a (z : 𝓞 K), d • (π a * ρ z) ∈ ψ.range := fun a z => by
    rw [← (RingOfIntegers.basis K).sum_repr z, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, map_zsmul, mul_smul_comm, smul_comm]
    choose A hA using fun p q => hd ((a, i), p, q)
    exact zsmul_mem (RingHom.mem_range.2 ⟨of A, Matrix.ext fun p q => (hA p q).trans (nsmul_eq_mul _ _).symm⟩) _
  have aux_sym_4725 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ B, ψ (1 + (3 : ℤ) • B) = G ε := fun ε e => by
    choose z hz using fun a => aux_decl_54 e (2 * wt a)
    obtain ⟨B, hB⟩ := sum_mem fun a (_ : a ∈ Finset.univ) => aux_sym_7635 a (z a)
    refine ⟨B, ?_⟩
    rw [map_add, map_one, map_zsmul, hB, hG, ← p2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ((ε : K) ^ 2) ^ wt a = 1 + (3 : ℤ) • d • (z a : K) := by
      have := congrArg (algebraMap (𝓞 K) K) (hz a)
      rw [map_sub, map_mul, map_one, map_natCast, sub_eq_iff_eq_add'] at this
      rw [← zpow_ofNat, ← _root_.zpow_mul, ← Units.coe_zpow]
      exact this.trans (by rw [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl)
    rw [e1, map_add, map_one, map_zsmul, map_nsmul, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
  have aux_sym_5959 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ γ ∈ D.aux_sym_5807 3, aux_sym_5088 γ = G ε := fun ε e => by
    have inj : Function.Injective ψ := Matrix.map_injective Int.cast_injective
    obtain ⟨B, hB⟩ := aux_sym_4725 ε e
    obtain ⟨B', hB'⟩ := aux_sym_4725 _ (aux_decl_54 e (-1))
    rw [Units.coe_zpow, _root_.zpow_neg_one] at hB'
    have r := aux_sym_10718 _ (Units.coe_ne_zero ε)
    rw [← hB, show φ (ψ (1 + (3 : ℤ) • B)) = (1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ) from
      Matrix.ext fun _ _ => Rat.cast_intCast _] at r
    obtain ⟨γ, m, e⟩ := aux_lem_24660 (A' := 1 + (3 : ℤ) • B') (inj (by
      rw [map_mul, hB, hB', map_one, g2 _ (Units.coe_ne_zero ε)])) r
    exact ⟨γ, m, (congrArg ψ e).trans hB⟩
  obtain ⟨ε, c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_112 h1 (mul_pos three_pos d0) (mul_pos two_pos P0) δ0
  choose γ m e using fun w => aux_sym_5959 (ε w) (c1 w).1
  have aux_sym_2767 : ∀ r : InfinitePlace K → ℚ, ∑ w, r w • ρ (((ε w : K) ^ 2) ^ (2 * P)) = ρ (∑ w, r w • ((ε w : K) ^ 2) ^ (2 * P)) := fun r => by
    simp only [map_sum, map_rat_smul]
  refine ⟨_, inferInstance, γ, fun w => ρ (((ε w : K) ^ 2) ^ (2 * P)), c, fun w => ⟨m w, (c1 w).2, (hρ _).2 ⟨_, rfl⟩, fun j => ?_⟩, c2,
    by rw [aux_sym_2767, aux_sym_10146, map_one], fun ω o => ?_⟩
  · have : aux_sym_5088 (γ w ^ P) = G (ε w) ^ P := by rw [← e]; exact (congrArg ψ (Units.val_pow_eq_pow_val _ _)).trans (map_pow ψ _ _)
    rw [this, ← p1, mulVec_mulVec, mulVec_mulVec, aux_sym_8244, cm]
  obtain ⟨x, rfl⟩ := (hρ ω).1 o
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (aux_sym_10046.ge (Submodule.mem_top : x ∈ _))
  exact ⟨r, by rw [aux_sym_2767, hr]⟩

end aux_sym_6671.aux_sym_10278.aux_sym_7733

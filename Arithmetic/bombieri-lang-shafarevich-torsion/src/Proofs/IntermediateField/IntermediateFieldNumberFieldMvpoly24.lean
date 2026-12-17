module

public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
open aux_sym_5167.aux_sym_6953.Dual Polynomial NumberField
namespace aux_sym_5167.aux_sym_6953.AuxNs108

namespace IntermediateFieldNumberFieldNs16

theorem eval_of_poly_coeff_lem_2 {p : aux_sym_7787[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : aux_sym_7787} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ aux_sym_7787) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem mem_of_mvpoly_lem_111 {G : ℕ} {L : aux_decl_563} {P : MvPolynomial (Fin G) aux_sym_7787} (h : mvpolyCoeffDef_7 L P) (u₀ : Fin G → ℤ) :
    aux_sym_636 u₀ P ∈ L ∧ IsIntegral ℤ (aux_sym_636 u₀ P) := by
  rw [aux_sym_636, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ aux_sym_7787) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem alg_hom_mem_of_poly_coeff_lem {f : aux_sym_7787[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ aux_sym_7787) aux_sym_7787) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem aux_lem_27087 {f : aux_sym_7787[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : aux_sym_7787}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, h_step_6425⟩ := lifts_and_natDegree_eq_and_monic (alg_hom_mem_of_poly_coeff_lem hf) hm
  have : IsIntegral (integralClosure ℤ aux_sym_7787) α := ⟨F, h_step_6425, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem coeff_of_poly_lem_13 {f : aux_sym_7787[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : aux_sym_7787}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := alg_hom_mem_of_poly_coeff_lem hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ aux_sym_7787) aux_sym_7787) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem poly_sum_aux {E : Type} [Field E] (φ ψ : aux_sym_7787 →+* E) {f : aux_sym_7787[X]} {α s : aux_sym_7787} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have aux_sym_706 : f ≠ 0 := by rintro rfl; simp at hs
  have aux_sym_8921 : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root aux_sym_706 hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt aux_sym_8921), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have h_step_42051 : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, h_step_42051, ← map_mul, hs, map_one]
  · have aux_sym_5060 : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [aux_sym_5060, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem sum_lem_226 {E : Type} [CommRing E] (φ ψ : aux_sym_7787 →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → aux_sym_7787) (A B : ∀ x, κ x → aux_sym_7787) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra aux_sym_7787 ℂ]

def intermediateFieldRingHomAlgHomDef (σ : ℂ ≃+* ℂ) : IntermediateField ℚ aux_sym_7787 :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap aux_sym_7787 ℂ)) (algebraMap aux_sym_7787 ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem alg_hom_complex_iff_of_ring_hom_lem {σ : ℂ ≃+* ℂ} {y : aux_sym_7787} : y ∈ intermediateFieldRingHomAlgHomDef σ ↔ σ (algebraMap aux_sym_7787 ℂ y) = algebraMap aux_sym_7787 ℂ y :=
  Iff.rfl

theorem aux_lem_5620 {L : aux_decl_563} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → aux_sym_7787}
    (h : RingHomAlgHomComplexStruct L m θ θ') (hm : m ∣ m') : RingHomAlgHomComplexStruct L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.aux_sym_545 j).1, (h.aux_sym_545 j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.aux_sym_545 j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := aux_sym_7787) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem aux_lem_475 {L L' : aux_decl_563} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → aux_sym_7787} (hd : RingHomAlgHomComplexStruct L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → aux_sym_7787[X]) (α s : R → aux_sym_7787) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (h_step_41376 : L ≤ L')
    (h_step_10563 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, AuxNs5938 σ L → (∀ x, σ (algebraMap aux_sym_7787 ℂ (α x)) = algebraMap aux_sym_7787 ℂ (α x)) → AuxNs5938 σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ h_step_43419 : J' → aux_sym_7787), RingHomAlgHomComplexStruct L' (m * n ^ Fintype.card R) ϑ h_step_43419 := by
  have h_step_21016 : ∀ x, IsIntegral ℤ (α x) := fun x => aux_lem_27087 (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → aux_sym_7787 := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → aux_sym_7787 := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (h_step_41376 (hd.aux_sym_545 p.1).1) (prod_mem fun x _ => pow_mem (h_step_10563 x) _)
  · exact (hd.aux_sym_545 p.1).2.1.mul (IsIntegral.prod _ fun x _ => (h_step_21016 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : aux_sym_7787) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.aux_sym_545 p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (coeff_of_poly_lem_13 (fun k => (hf x k).2) (h_step_21016 x) _).mul (hns x))
  · have := sum_lem_226 (RingHom.id aux_sym_7787) (RingHom.id aux_sym_7787) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using poly_sum_aux (RingHom.id aux_sym_7787) (RingHom.id aux_sym_7787) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := sum_lem_226 ((σ : ℂ →+* ℂ).comp (algebraMap aux_sym_7787 ℂ)) (algebraMap aux_sym_7787 ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : AuxNs5938 σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap aux_sym_7787 ℂ (α x)) ≠ algebraMap aux_sym_7787 ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using poly_sum_aux ((σ : ℂ →+* ℂ).comp (algebraMap aux_sym_7787 ℂ)) (algebraMap aux_sym_7787 ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end IntermediateFieldNumberFieldNs16

open IntermediateFieldNumberFieldNs16

theorem aux_lem_14400 : numberFieldComplexDef_6 → numberFieldMvpolyComplexDef := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq aux_sym_2075 using fun i => (hΦ i).simple
  choose c hc aux_sym_7077 using aux_sym_2075
  set f : ι → aux_sym_7787[X] := fun i => (Φ i).map (aux_sym_636 u₀) with h_step_21895
  have hn' : (n : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [h_step_21895, coeff_map]
    exact mem_of_mvpoly_lem_111 ((hΦ i).aux_sym_545.2 k) u₀
  have h_step_41791 : ∀ i k, IsIntegral ℤ (((b i).map (aux_sym_636 u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (mem_of_mvpoly_lem_111 (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (aux_sym_636 u₀)).eval α * (f i).derivative.eval α = aux_sym_636 u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (aux_sym_636 u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (aux_sym_636 u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have aux_sym_5102 : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset aux_sym_7787 := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set aux_sym_7787)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : aux_decl_563 := L ⊔ IntermediateField.adjoin ℚ (S : Set aux_sym_7787)
  have : NumberField L' := { }
  have h_step_32007 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (aux_sym_5102 i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : aux_sym_7787) *
      (((b x.1).map (aux_sym_636 u₀)).eval (x.2 : aux_sym_7787) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((aux_sym_5102 i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (aux_sym_636 u₀)).eval α * c i / n)
        = ((b i).map (aux_sym_636 u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, aux_sym_7077 i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : aux_sym_7787) * (((b x.1).map (aux_sym_636 u₀)).eval (x.2 : aux_sym_7787) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : aux_sym_7787) * (((b i).map (aux_sym_636 u₀)).eval α * c i / n) = ((b i).map (aux_sym_636 u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (eval_of_poly_coeff_lem_2 (h_step_41791 i) (aux_lem_27087 (hm i) (fun k => (hf i k).2) ((aux_sym_5102 i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, AuxNs5938 σ L → (∀ x : R, σ (algebraMap aux_sym_7787 ℂ x.2) = algebraMap aux_sym_7787 ℂ x.2) → AuxNs5938 σ L' := by
    intro σ hL hR
    have hle : L' ≤ intermediateFieldRingHomAlgHomDef σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact alg_hom_complex_iff_of_ring_hom_lem.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, h_step_43419, hd'⟩ := aux_lem_475 (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : aux_sym_7787))
    (fun x => ((b x.1).map (aux_sym_636 u₀)).eval (x.2 : aux_sym_7787) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (aux_sym_5102 _ _).1 x.2.2) hs hns le_sup_left (fun x => h_step_32007 _ _ ((aux_sym_5102 _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, h_step_43419, le_sup_left, h_step_32007,
    aux_lem_5620 hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end aux_sym_5167.aux_sym_6953.AuxNs108

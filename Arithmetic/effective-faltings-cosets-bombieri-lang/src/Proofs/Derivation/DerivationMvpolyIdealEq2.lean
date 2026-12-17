module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation38
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1304
open MvPolynomial aux_sym_5167.AuxNs3151 TensorProduct

variable (S : AuxNs1802) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}

private theorem aeval_eq_of_mvpoly_lem_114 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aux_ne_zero_lem_855 {r : ℕ} {L : Type} [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) :
    ∃ o, x o ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

private theorem of_finset_lem_155 {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {L : Type}
    [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) : InteriorInternal Λ x := by
  obtain ⟨o, ho⟩ := aux_ne_zero_lem_855 hx
  exact ⟨o, hΛ o, ho⟩

private theorem aeval_eq_zero_of_mvpoly_lem_39 {τ κ : Type} [Finite τ] {σ : κ → MvPolynomial τ S.k}
    {q : MvPolynomial τ S.k} (hq : ∀ y : τ → S.E, (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {L : Type} [Field L] [Algebra S.k L] {x : τ → L} (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Nontrivial (L ⊗[S.k] S.E) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S.k L S.E
    (algebraMap S.k L).injective (algebraMap S.k S.E).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (L ⊗[S.k] S.E)
  letI : Field (L ⊗[S.k] S.E ⧸ M) := Ideal.Quotient.field M
  let φ : L →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeLeft
  let ψ : S.E →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeRight
  letI : Algebra S.E (L ⊗[S.k] S.E ⧸ M) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E (L ⊗[S.k] S.E ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hφ : ∀ p : MvPolynomial τ S.k, aeval (fun t => φ (x t)) p = φ (aeval x p) := fun p => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let I : Ideal (MvPolynomial τ S.E) := Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : map (algebraMap S.k S.E) q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_map_algebraMap]
    exact hq y fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have aux_sym_5181 : I ≤ RingHom.ker (aeval (fun t => φ (x t)) : MvPolynomial τ S.E →ₐ[S.E] L ⊗[S.k] S.E ⧸ M) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap, hφ, hx i, map_zero]
  have h := aux_sym_5181 hN
  rw [RingHom.mem_ker, map_pow, aeval_map_algebraMap, hφ] at h
  exact (map_eq_zero_iff φ φ.toRingHom.injective).1 (pow_eq_zero_iff'.mp h).1

private theorem aeval_eq_zero_of_mvpoly_lem_48 (hΛ : ∀ b, S.ω.Λ b = ∅) {f : MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ}
    (hf : f.IsHomogeneous e) (h : ∀ P : S.G.AuxStruct13 S.E, aeval P.1.rep f = 0) {y : Fin (S.r + 1) → S.E}
    (hy0 : y ≠ 0) (hy : ∀ i, aeval y (S.ρ i) = 0) : aeval y f = 0 := by
  obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hy (of_finset_lem_155 hΛ hy0)
  obtain ⟨u, hu, hrep⟩ := hP.aux_lem_11091 (AuxNs3590.AuxStruct13.aux_lem_21389 P)
  have := h P
  rw [hrep, aeval_eq_of_mvpoly_lem_114 hf, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hu)

theorem aeval_iff_lem (hΛ : ∀ b, S.ω.Λ b = ∅) (h_step_44265 : AuxNs70 ρ₁) (h_step_45035 : S.mvpolyIdealAevalDef_7 ρ₁) {L : Type} [Field L]
    [Algebra S.k L] {x : Fin (S.r + 1) → L} (hx : x ≠ 0) :
    (∀ i, aeval x (S.ρ i) = 0) ↔ ∀ i, aeval x (ρ₁ i) = 0 := by
  obtain ⟨o, ho⟩ := aux_ne_zero_lem_855 hx
  constructor
  · intro hρ i
    obtain ⟨e, he⟩ := h_step_44265 i
    have h_step_31441 : ∀ P : S.G.AuxStruct13 S.E, aeval P.1.rep (ρ₁ i) = 0 :=
      (h_step_45035 (ρ₁ i) e he).2 fun j => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨i, rfl⟩⟩
    have h := aeval_eq_zero_of_mvpoly_lem_39 S (σ := S.ρ) (q := X o * ρ₁ i) (fun y hy => by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [map_mul, aeval_eq_zero_of_mvpoly_lem_48 S hΛ he h_step_31441 hy0 hy, mul_zero]) hρ
    rw [map_mul, aeval_X, mul_eq_zero] at h
    exact h.resolve_left ho
  · intro h_step_39170 i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_step_45035 (S.ρ i) e he).1 (fun P => P.2.1 i) o
    have aux_sym_5181 : Ideal.span (Set.range ρ₁) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.k →ₐ[S.k] L) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact h_step_39170 j
    have h := RingHom.mem_ker.1 (aux_sym_5181 hN)
    rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ho)

private def auxDef_3016 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) : L :=
  ∑ l, y l * aeval x (pderiv l p)

private theorem sum_eq_of_mvpoly_finset_lem_11 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (S.r + 1)) S.k) :
    auxDef_3016 S x y (∑ j ∈ s, f j) = ∑ j ∈ s, auxDef_3016 S x y (f j) := by
  simp only [auxDef_3016, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem aeval_eq_of_mvpoly_lem_235 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p q : MvPolynomial (Fin (S.r + 1)) S.k) :
    auxDef_3016 S x y (p * q) = auxDef_3016 S x y p * aeval x q + aeval x p * auxDef_3016 S x y q := by
  simp only [auxDef_3016, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem aux_lem_31654 (h_step_45035 : S.mvpolyIdealAevalDef_7 ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L}
    (h : AuxNs332 ρ₁ x y) : AuxNs332 S.ρ x y := by
  obtain ⟨hx0, hx⟩ := h
  obtain ⟨o, ho⟩ := aux_ne_zero_lem_855 hx0
  refine ⟨hx0, fun i => ?_⟩
  obtain ⟨e, he⟩ := S.homogeneous i
  obtain ⟨N, hN⟩ := (h_step_45035 (S.ρ i) e he).1 (fun P => P.2.1 i) o
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
  have h0 : aeval x (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hx j).1, mul_zero]
  rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h0
  have h_step_22640 := h0.resolve_left (pow_ne_zero _ ho)
  refine ⟨h_step_22640, ?_⟩
  have h1 : auxDef_3016 S x y (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, sum_eq_of_mvpoly_finset_lem_11]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : auxDef_3016 S x y (ρ₁ j) = 0 := (hx j).2
    rw [aeval_eq_of_mvpoly_lem_235, (hx j).1, hd, mul_zero, mul_zero, add_zero]
  rw [aeval_eq_of_mvpoly_lem_235, h_step_22640, mul_zero, zero_add, map_pow, aeval_X, mul_eq_zero] at h1
  exact h1.resolve_left (pow_ne_zero _ ho)

private theorem aeval_eq_zero_of_mvpoly_lem_12 {κ : Type} (σ : κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hF : ∀ u v : Fin (S.r + 1) → S.E, u ≠ 0 → v ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → (∀ i, aeval v (S.ρ i) = 0) →
      (∀ t, aeval (Sum.elim u v) (σ t) = 0) → aeval (Sum.elim u v) F = 0)
    {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) (hσ : ∀ t, aeval (Sum.elim x y) (σ t) = 0) :
    aeval (Sum.elim x y) F = 0 := by
  obtain ⟨a, ha⟩ := aux_ne_zero_lem_855 hx0
  obtain ⟨b, hb⟩ := aux_ne_zero_lem_855 hy0
  let T : (S.ι ⊕ S.ι) ⊕ κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    Sum.elim (Sum.elim (fun i => rename Sum.inl (S.ρ i)) fun i => rename Sum.inr (S.ρ i)) σ
  have h := aeval_eq_zero_of_mvpoly_lem_39 S (σ := T) (q := X (Sum.inl a) * X (Sum.inr b) * F) (x := Sum.elim x y)
    (fun z hz => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, z = Sum.elim u v :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hu : ∀ i, aeval u (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inl i))
      have aux_sym_6589 : ∀ i, aeval v (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inr i))
      have hs : ∀ t, aeval (Sum.elim u v) (σ t) = 0 := fun t => by simpa [T] using hz (Sum.inr t)
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases aux_sym_10642 : v = 0
      · simp [aux_sym_10642]
      rw [map_mul, hF u v hu0 aux_sym_10642 hu aux_sym_6589 hs, mul_zero])
    (by
      rintro ((i | i) | t)
      · simpa [T, aeval_rename] using hx i
      · simpa [T, aeval_rename] using hy i
      · simpa [T] using hσ t)
  rw [map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

private theorem aux_eq_lem_9735 {r : ℕ} {L : Type} [Field L] {v w : Fin (r + 1) → L} (aux_sym_6589 : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ a b, v a * w b = v b * w a) : Projectivization.mk L v aux_sym_6589 = Projectivization.mk L w hw := by
  obtain ⟨l, hl⟩ := aux_ne_zero_lem_855 hw
  refine (Projectivization.mk_eq_mk_iff' L v w aux_sym_6589 hw).2 ⟨v l / w l, funext fun c => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h l c, mul_div_assoc, div_self hl, mul_one]

private def auxDef_8654 (hΛ : ∀ b, S.ω.Λ b = ∅) (h_step_44265 : AuxNs70 ρ₁) (h_step_45035 : S.mvpolyIdealAevalDef_7 ρ₁) (ω₁ : AuxNs3590 ρ₁)
    (h_step_23900 : ∀ b, ω₁.Λ b = ∅) (L : Type) [Field L] [Algebra S.k L] : S.ω.AuxStruct13 L ≃ ω₁.AuxStruct13 L where
  toFun P := ⟨P.1, (aeval_iff_lem S hΛ h_step_44265 h_step_45035 P.1.rep_nonzero).1 P.2.1, of_finset_lem_155 h_step_23900 P.1.rep_nonzero⟩
  invFun P := ⟨P.1, (aeval_iff_lem S hΛ h_step_44265 h_step_45035 P.1.rep_nonzero).2 P.2.1, of_finset_lem_155 hΛ P.1.rep_nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mvpoly_iff_lem_5 (hΛ : ∀ b, S.ω.Λ b = ∅) (h_step_44265 : AuxNs70 ρ₁) (h_step_45035 : S.mvpolyIdealAevalDef_7 ρ₁) {n : ℕ}
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (h_step_25479 : ∀ (P Q : S.G.AuxStruct13 S.E) x y, P.AuxNs346 x → Q.AuxNs346 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l))
    (ω₁ : AuxNs3590 ρ₁) (h_step_23900 : ∀ b, ω₁.Λ b = ∅) (κ : Fin ω₁.g → Fin S.ω.g → S.k)
    (hκ : ∀ (L : Type) [Field L] [Algebra S.k L] (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), ω₁.auxDef_5983 o x →
      ∀ a (D : Derivation S.k L L), ω₁.aux_sym_42 a o x D = ∑ a', algebraMap S.k L (κ a a') * S.ω.aux_sym_42 a' o x D) :
    ∃ (G₁ : ω₁.AuxNs4382) (e : S.G.AuxStruct13 S.E ≃+ G₁.AuxStruct13 S.E),
      (∀ p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k → Prop, (∀ j l, p (law j l)) → ∀ j l, p (G₁.law j l)) ∧
      ∀ P x, (e P).AuxNs346 x ↔ P.AuxNs346 x := by
  let aux_sym_9551 := auxDef_8654 S hΛ h_step_44265 h_step_45035 ω₁ h_step_23900
  have aux_sym_6647 : ∀ {L : Type} [Field L] [Algebra S.k L] {x : Fin (S.r + 1) → L}, x ≠ 0 →
      (∀ i, aeval x (ρ₁ i) = 0) → ∀ i, aeval x (S.ρ i) = 0 := fun hx h => (aeval_iff_lem S hΛ h_step_44265 h_step_45035 hx).2 h
  have h_step_16316 : ∀ {u : Fin (S.r + 1) → S.E}, u ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → ∃ P : S.G.AuxStruct13 S.E, P.AuxNs346 u :=
    fun hu0 hu => AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous hu (of_finset_lem_155 hΛ hu0)
  have h_step_19501 : ∀ {L : Type} [Field L] [Algebra S.k L] (P Q : S.G.AuxStruct13 L) (x y : Fin (S.r + 1) → L), P.AuxNs346 x →
      Q.AuxNs346 y → ∀ j j' a b, aeval (Sum.elim x y) (law j a * S.G.law j' b - law j b * S.G.law j' a) = 0 := by
    intro L _ _ P Q x y hx hy j j' a b
    refine aeval_eq_zero_of_mvpoly_lem_12 S (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) ?_
      hx.aux_sym_356 hy.aux_sym_356 (hx.aeval_lem_2 S.homogeneous) (hy.aeval_lem_2 S.homogeneous) (fun t => t.elim)
    intro u v hu0 aux_sym_10642 hu aux_sym_6589 _
    obtain ⟨P', hP'⟩ := h_step_16316 hu0 hu
    obtain ⟨Q', hQ'⟩ := h_step_16316 aux_sym_10642 aux_sym_6589
    simp only [map_sub, map_mul]
    by_cases hV : ∀ l, aeval (Sum.elim u v) (law j l) = 0
    · rw [hV a, hV b]; ring
    by_cases hW : ∀ l, aeval (Sum.elim u v) (S.G.law j' l) = 0
    · rw [hW a, hW b]; ring
    push Not at hV hW
    obtain ⟨l, hl⟩ := hV
    obtain ⟨l', hl'⟩ := hW
    have h1 := (h_step_25479 P' Q' u v hP' hQ').2 j l hl
    have h2 := S.G.sound S.E P' Q' u v hP' hQ' j' l' hl'
    obtain ⟨c, -, hc⟩ := h1.aux_lem_11091 h2
    have hca := congrFun hc a
    have hcb := congrFun hc b
    simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
    rw [hca, hcb]
    ring
  let grp : ∀ (L : Type) [Field L] [Algebra S.k L], AddCommGroup (ω₁.AuxStruct13 L) := fun L _ _ =>
    @Equiv.addCommGroup _ _ (aux_sym_9551 L).symm (S.G.group L)
  refine ⟨{ group := grp, n := n, law := law, complete := ?_, sound := ?_, invariant := ?_ },
    { toEquiv := aux_sym_9551 S.E, map_add' := fun _ _ => rfl }, fun p hp j l => hp j l, fun _ _ => Iff.rfl⟩
  · intro L _ _ P Q x y hx hy
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    have h := aeval_eq_zero_of_mvpoly_lem_12 S (fun aux_sym_6436 : Fin n × Fin (S.r + 1) => law aux_sym_6436.1 aux_sym_6436.2) (F := 1)
      (fun u v hu0 aux_sym_10642 hu aux_sym_6589 hs => by
        obtain ⟨P', hP'⟩ := h_step_16316 hu0 hu
        obtain ⟨Q', hQ'⟩ := h_step_16316 aux_sym_10642 aux_sym_6589
        obtain ⟨j, l, hjl⟩ := (h_step_25479 P' Q' u v hP' hQ').1
        exact absurd (hs (j, l)) hjl)
      hx.aux_sym_356 hy.aux_sym_356 (aux_sym_6647 hx.aux_sym_356 (hx.aeval_lem_2 h_step_44265)) (aux_sym_6647 hy.aux_sym_356 (hy.aeval_lem_2 h_step_44265))
      fun aux_sym_6436 => aux_sym_8036 aux_sym_6436.1 aux_sym_6436.2
    simp at h
  · intro L _ _ P Q x y hx hy j l hjl
    have hx' : ((aux_sym_9551 L).symm P).AuxNs346 x := hx
    have hy' : ((aux_sym_9551 L).symm Q).AuxNs346 y := hy
    obtain ⟨j', l', h_step_33745⟩ := S.G.complete L ((aux_sym_9551 L).symm P) ((aux_sym_9551 L).symm Q) x y hx' hy'
    have hW := S.G.sound L ((aux_sym_9551 L).symm P) ((aux_sym_9551 L).symm Q) x y hx' hy' j' l' h_step_33745
    have aux_sym_10642 : (fun l => aeval (Sum.elim x y) (law j l)) ≠ 0 := fun h0 => hjl (congrFun h0 l)
    refine ⟨aux_sym_10642, (aux_eq_lem_9735 aux_sym_10642 hW.aux_sym_356 fun a b => ?_).trans hW.2⟩
    have := h_step_19501 _ _ x y hx' hy' j j' a b
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · intro L _ _ P Q x y z o o' h_step_39265 hx hy hz h_step_12583 h_step_29871 h_step_43680 a D
    have aux_sym_7472 : ∀ {o} {w : Fin (S.r + 1) → L}, ω₁.auxDef_5983 o w → S.ω.auxDef_5983 o w := fun {o w} h =>
      ⟨hΛ o, h.2.1, aux_sym_6647 (fun h0 => zero_ne_one ((congrFun h0 o).symm.trans h.2.1)) h.2.2⟩
    have hx' : ((aux_sym_9551 L).symm P).AuxNs346 x := hx
    have hy' : ((aux_sym_9551 L).symm Q).AuxNs346 y := hy
    have hz' : ((S.G.group L).sub ((aux_sym_9551 L).symm P) ((aux_sym_9551 L).symm Q)).AuxNs346 z := hz
    rw [hκ L h_step_39265 z h_step_43680, hκ L o x h_step_12583, hκ L o' y h_step_29871, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← mul_sub, S.G.invariant L _ _ x y z o o' h_step_39265 hx' hy' hz' (aux_sym_7472 h_step_12583) (aux_sym_7472 h_step_29871) (aux_sym_7472 h_step_43680) a' D]

end AuxNs3019.AuxNs3294.AuxNs1304

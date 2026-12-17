import Mathlib.Data.Matrix.ColumnRowPartitioned
import Proofs.NumberField.NumberFieldLocalRingRingHom2
import Proofs.NumberField.NumberFieldPadicPolyNonempty
import Proofs.Scheme.SchemeMvpolyPolyEq4
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq17
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq43

section

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197
namespace aux_sym_4781.AuxNs6036.AuxNs4048

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : auxDef_6726 →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : intermediateFieldDef_80}

theorem exists_of_complex_lem_38 (h : AuxNs1904 e Λ f) {g : RingAut auxDef_6726}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, complexDef_228 f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', complexDef_228 f σ z w ∧ complexDef_228 f σ z' w' ∧
        complexDef_228 f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, complexDef_164 f σ φ := by
  have ex : ∀ z, ∃ w, complexDef_228 f σ z w :=
    fun z => h.complex_eq_of_mvpoly_eval_lem_8 (fun n =>
    ne_zero_of_complex_lem_75 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have aux_sym_4629 : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.aux_ne_zero_lem_110 (continuous_eval_of_mvpoly_lem_3
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← aux_sym_4629, hc, eval_eq_of_mvpoly_ring_hom_lem_26 e hp, k, mul_zero, map_zero])
      rw [aux_sym_4629, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, complexDef_228 f σ (z 0) (w 0) →
    complexDef_228 f σ (z 1) (w 1) →
      complexDef_228 (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine exists_of_complex_lem_26 h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, aux_sym_6589⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := of_complex_lem_359 (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (iff_of_complex_lem_99 h aux_sym_6589).2
    ((iff_of_complex_lem_99 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) aux_sym_6589 b)).1 k 0
      trivial)

theorem eq_of_complex_lem_960 (h : AuxNs1904 e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (aux_sym_1139 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : auxDef_8156 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : auxDef_8156 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      complexDef_228 f σ (r a) (r a')) :
    ∃ (A : AuxNs4790 K) (c u : _) (π : Q ⧸ L →+ auxDef_4766 A), AuxNs4450 e A c Λ f u ∧
      (∀ a : Q, AuxNs5425.ringHomDef_94 A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.alg_hom_exists_of_complex_lem K fun σ s => by
    obtain ⟨g₀, h₀⟩ := eq_of_ring_hom_lem_10 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : auxDef_8156 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine exists_of_complex_lem_38 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := aux_sym_1139 z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := aux_sym_1139 w n n0 m
      obtain ⟨b', rfl⟩ := aux_sym_1139 w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.complex_iff_lem_82 (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ auxDef_4766 A := .mk' j fun a b => injective_of_ring_hom_complex_lem_3 A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have aux_sym_3336 : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (injective_of_ring_hom_complex_lem_3 A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (aux_sym_3336 a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      injective_of_ring_hom_complex_lem_3 A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((aux_sym_3336 a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (AuxNs5425.ringHomDef_94 A e rfl P)
    obtain ⟨a, rfl⟩ := aux_sym_1139 z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, injective_of_ring_hom_complex_lem_3 A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := eq_of_ring_hom_lem_367 e g.1
    rw [← q]
    exact (hj a').trans ((k.complex_iff_lem_42 s (hj a) _).2 (co g σ s a a' q.symm)).symm

end aux_sym_4781.AuxNs6036.AuxNs4048

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs6036.AuxNs4048

open Matrix
variable {g : ℕ} {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726} {L : intermediateFieldDef_80}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : auxDef_12653 (Fin g) → auxDef_6726} {Φ : AuxNs3220.auxDef_7828 L (Fin g)}

noncomputable def complexDef_210 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => matrixComplexDef_131 Ω (aux_sym_1429 l)) fun l l' => by
    rw [aux_eq_lem_5877, aux_eq_lem_8354]).range

theorem aux_eq_lem_5495 (h : MatrixRingHomComplexStruct e Ω c ε θ) (a : auxDef_12653 (Fin g))
    (b : auxDef_246 (Fin g) 4) :
    auxDef_6720 4 Ω (aux_sym_10426 a) b = c * e (auxDef_12635 4 ε θ a b) := by
  rw [← aux_eq_lem_6559, auxDef_12635, auxDef_12635, map_mul, h.ex, h.aux_sym_5344, mul_left_comm]

theorem complex_ne_zero_lem_17 (h : MatrixRingHomComplexStruct e Ω c ε θ)
    (a : auxDef_12653 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω (aux_sym_10426 a)) = t • fun b =>
      e (auxDef_12635 4 ε θ a b) := by
  have k := h.sg.aux_eq_lem_5758 4 (aux_sym_10426 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_14 _)) fun z : c = 0 =>
    h.sg.aux_ne_zero_lem_59 (m := 4) (by decide)
    four_ne_zero (aux_sym_10426 a) (funext fun b => by
      rw [aux_eq_lem_5495 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (aux_eq_lem_5495 h a)

theorem eq_of_complex_lem_23 (h : AuxNs628 Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ complexDef_210 Ω) :
    ∃ a, matrixComplexDef_131 Ω (aux_sym_10426 a) = z := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := aux_eq_lem_14696 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem aux_lem_27942 (h : MatrixRingHomComplexStruct e Ω c ε θ) :
    AuxNs1904 e (complexDef_210 Ω) (matrixComplexDef_132 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨Λ, m, k⟩ := ring_hom_complex_iff_lem_11 h.sg
  obtain rfl : Λ = complexDef_210 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((complexDef_210 Ω).comap (P : auxDef_5114 (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.aux_sym_8220, k.aux_sym_1588, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := eq_of_complex_lem_23 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := complex_ne_zero_lem_17 h a
  exact ⟨t, _, ht⟩

theorem aux_eq_lem_1093 (h : MatrixRingHomComplexStruct e Ω c ε θ)
    (co : AuxNs3220.auxDef_13986 ε θ Φ) :
    ∃ (A : AuxNs4790 L) (d u : _) (π : auxDef_12653 (Fin g) ⧸ auxDef_6338
      (Fin g) →+ auxDef_4766 A),
      AuxNs4450 e A d (complexDef_210 Ω) (matrixComplexDef_132 4 Ω) u ∧
        (∀ a : auxDef_12653 (Fin g),
        AuxNs5425.ringHomDef_94 A e rfl (π a) = u (matrixComplexDef_131 Ω (aux_sym_10426 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  refine eq_of_complex_lem_960 (aux_lem_27942 h) (.mk' (fun a =>
    matrixComplexDef_131 Ω (aux_sym_10426 a)) fun a b => by
    rw [← aux_eq_lem_8354]
    refine congrArg (matrixComplexDef_131 Ω) ?_
    ext <;> simp [aux_sym_10426]) (fun a =>
      ?_) (eq_of_complex_lem_23 h.sg) aux_ne_zero_lem_182 Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans aux_iff_lem_353.symm
    change matrixComplexDef_131 Ω _ = matrixComplexDef_131 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := complex_ne_zero_lem_17 h a
    obtain ⟨t', t0, ht'⟩ := complex_ne_zero_lem_17 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω (aux_sym_10426 a)) b) = _ *
      matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω (aux_sym_10426 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem number_field_eq_of_matrix_complex_lem {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e} (t : AuxNs4145 A Ω j)
    (hε : ∀ t, e (ε t) = complexExpDef_7 t) :
      ∃ (M : intermediateFieldDef_80) (_ : NumberField M) (X : MatrixRingHomComplexStruct2 M e ε (Fin g)) (π : _),
      AuxNs872 A X π ∧ X.Ω = Ω ∧ ∀ a,
        AuxNs5425.ringHomDef_94 A e rfl (π a) = j (aux_sym_10426 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs5425.ringHomDef_94 A (i := algebraMap K auxDef_6726) e rfl
  have inj : Function.Injective io := injective_of_ring_hom_lem_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ringHomAlgHomComplexDef_26 A e} (q : n • y = 0) : ∃ P, io P = y :=
    eq_of_ring_hom_alg_hom_lem_34
      (aux_lem_12413 aux_lem_20477) rfl z q
  have tor : ∀ {n} {a : auxDef_12653 (Fin g)}, n • a ∈ auxDef_6338 _ →
    (m * n) • j (aux_sym_10426 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (aux_iff_lem_647.2 ha)
  choose π₀ hπ using fun a : auxDef_12653 (Fin g) => show ∃ y, io y = j (auxDef_108 g a) by
    obtain ⟨n, n0, hn⟩ := aux_ne_zero_lem_182 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : auxDef_12653 (Fin g) →+ auxDef_4766 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (aux_sym_10426 a) := hπ
  have fx (σ : ringHomSubgroupDef_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ (ringHomAlgHomComplexDef_26 A e) :=
    { toFun σ := (ringHomComplexDef_41 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 (RingHom.id ℂ) ≫ P.schemeRingHomDef = _
        simp [schemeRingHomDef_28])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeRingHomDef =
          schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 (τ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef
        simp [schemeRingHomDef_28]) }
  have aux_sym_8265 (σ : ringHomSubgroupDef_2 (e '' K)) (ν : auxDef_8156 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs5425.ext (by
    change schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 e ≫ _ =
      schemeRingHomDef_28 e ≫ schemeRingHomDef_28 (ν.1 : auxDef_6726 →+* auxDef_6726) ≫ _
    rw [← Category.assoc, ← Category.assoc, eq_of_ring_hom_lem_136, eq_of_ring_hom_lem_136]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, aux_sym_5355, lc, hΦ⟩ :=
    AuxNs446.AuxNs3308.number_field_complex_ne_zero_lem (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finset_eq_lem_153 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_22 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.of_complex_lem_9 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((aux_sym_5355.ex r).trans (hε r).symm)
  have aux_sym_7594 (γ : auxDef_8156 M) (σ : auxDef_8156 K) (q : σ.1 = γ.1) (a a' : auxDef_12653 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := complex_eq_of_ring_hom_lem_10 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, aux_sym_8265 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.aux_lem_30526 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, AuxNs446.aux_lem_15547 aux_sym_5355 c0 lc
    ⟨max m' (max m 2), ?_⟩, aux_sym_5355⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, aux_sym_7594, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, aux_sym_1247⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine aux_sym_7594 γ (aux_decl_105 le γ) rfl a a (AuxNs5425.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ aux_sym_1247 (π a).aux_sym_4280 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AuxNs5425.aux_sym_4280 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact aux_iff_lem_853.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, aux_sym_3759, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := aux_eq_lem_4794 aux_sym_3759.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem complex_eq_of_matrix_lem_21 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    matrixComplexDef_131 Ω (aux_sym_1429 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, matrixComplexDef_131]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem number_field_alg_hom_eq_zero_of_matrix_lem {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ AuxNs5425 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : auxDef_14242 A = g) (x : complex_deriv_aux (U := U) t u) (s : AuxNs628 Ω)
      (aux_sym_3759 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : intermediateFieldDef_80) (_ : NumberField M) (X : MatrixRingHomComplexStruct2 M e ε (Fin g)) (π : _),
      AuxNs872 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K auxDef_6726) = σ ∧ ∀ a ∈ auxDef_6338 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : auxDef_6726 →+* ℂ, e.comp (algebraMap K auxDef_6726) = σ := by
    have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K auxDef_6726 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : auxDef_6726 →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : auxDef_6726 →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => aux_lem_1235 e (x := complexExpDef_7 t)
    (let _ := e.toAlgebra; (aux_lem_16873 t).tower_top auxDef_6726)
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  let j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ matrixComplexDef_131 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ auxDef_12532 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := aux_iff_lem_1042.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← complex_eq_of_matrix_lem_21]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := number_field_eq_of_matrix_complex_lem (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← complex_eq_of_matrix_lem_21, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, aux_sym_3759, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => injective_of_ring_hom_lem_10 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (aux_iff_lem_853.2 z)]

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}

theorem eq_of_number_field_finset_lem [NumberField K] (Y : Finset auxDef_6726) :
    ∃ m, ∀ g : auxDef_8156 K, ringHomPrimeDef_2 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := exists_of_subgroup_lem_2 (N := (ringHomSubgroupDef_2 (Y : Set auxDef_6726)).comap
    (auxDef_8156 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : aux_sym_9762 K => (aux_nonempty_lem_13 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : AuxNs6421 (aux_sym_9762.idealAlgHomNormDef_2 (e.comp (algebraMap K auxDef_6726))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).aux_iff_lem_1166 _).1 ((E.aux_iff_lem_1166 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem AuxNs872.aux_lem_17 (h : AuxNs872 A X π) (σ : auxDef_8156 K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := aux_ne_zero_lem_568 h a
  obtain ⟨a', e⟩ := h.aux_sym_1139 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem AuxNs872.aux_eq_lem_11211 (h : AuxNs872 A X π) {j : ℕ}
    {P : auxDef_4766 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem AuxNs872.eq_zero_of_number_field_lem_12 [NumberField K] [NumberField M]
    (h : AuxNs872 A X π) : ∃ m, ∀ σ : auxDef_8156 K, ringHomPrimeDef_2 m σ.1 →
    ∀ (j : ℕ) (P : auxDef_4766 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := finset_eq_of_number_field_lem M
  obtain ⟨m₁, h₁⟩ := eq_of_number_field_finset_lem (K := K) S
  obtain ⟨m₂, h₂⟩ := X.aux_sym_7835.aux_sym_4978
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := coprime_exists_lem (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.aux_eq_lem_11211 p
  let D : auxDef_4766 A →+ auxDef_4766 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine eq_zero_of_coprime_lem_5 π D hc d (aux_eq_lem_14413 (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.aux_lem_17 σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : auxDef_8156 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (AuxNs92.aux_lem_33256 i (le_max_left ..)))⟩, rfl⟩
  have u := h.aux_sym_7594 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ AuxNs92.aux_lem_33256 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}

theorem number_field_exists_lem_5 [NumberField K] (A : AuxNs4790 K) (hε : ∀ t,
    e (ε t) = complexExpDef_7 t) (h : auxDef_14242 A = g) :
    ∃ (M : intermediateFieldDef_80) (_ : NumberField M) (X : MatrixRingHomComplexStruct2 M e ε (Fin g)) (π : _),
      AuxNs872 A X π := by
  obtain ⟨Ω, j, t⟩ := exists_of_ring_hom_complex_lem_5 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs5425.ringHomDef_94 A (i := algebraMap K auxDef_6726) e rfl
  have inj : Function.Injective io := injective_of_ring_hom_lem_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ringHomAlgHomComplexDef_26 A e} (q : n • y = 0) : ∃ P, io P = y :=
    eq_of_ring_hom_alg_hom_lem_34
      (aux_lem_12413 aux_lem_20477) rfl z q
  have tor : ∀ {n} {a : auxDef_12653 (Fin g)}, n • a ∈ auxDef_6338 _ →
    (m * n) • j (aux_sym_10426 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (aux_iff_lem_647.2 ha)
  choose π₀ hπ using fun a : auxDef_12653 (Fin g) => show ∃ y, io y = j (auxDef_108 g a) by
    obtain ⟨n, n0, hn⟩ := aux_ne_zero_lem_182 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : auxDef_12653 (Fin g) →+ auxDef_4766 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (aux_sym_10426 a) := hπ
  have fx (σ : ringHomSubgroupDef_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ (ringHomAlgHomComplexDef_26 A e) :=
    { toFun σ := (ringHomComplexDef_41 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 (RingHom.id ℂ) ≫ P.schemeRingHomDef = _
        simp [schemeRingHomDef_28])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeRingHomDef =
          schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 (τ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef
        simp [schemeRingHomDef_28]) }
  have aux_sym_8265 (σ : ringHomSubgroupDef_2 (e '' K)) (ν : auxDef_8156 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs5425.ext (by
    change schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 e ≫ _ =
      schemeRingHomDef_28 e ≫ schemeRingHomDef_28 (ν.1 : auxDef_6726 →+* auxDef_6726) ≫ _
    rw [← Category.assoc, ← Category.assoc, eq_of_ring_hom_lem_136, eq_of_ring_hom_lem_136]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, aux_sym_5355, lc, hΦ⟩ :=
    AuxNs446.AuxNs3308.number_field_complex_ne_zero_lem (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finset_eq_lem_153 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_22 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.of_complex_lem_9 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((aux_sym_5355.ex r).trans (hε r).symm)
  have aux_sym_7594 (γ : auxDef_8156 M) (σ : auxDef_8156 K) (q : σ.1 = γ.1) (a a' : auxDef_12653 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := complex_eq_of_ring_hom_lem_10 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, aux_sym_8265 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.aux_lem_30526 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, AuxNs446.aux_lem_15547 aux_sym_5355 c0 lc
    ⟨max m' (max m 2), ?_⟩, aux_sym_5355⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, aux_sym_7594, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, aux_sym_1247⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine aux_sym_7594 γ (aux_decl_105 le γ) rfl a a (AuxNs5425.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ aux_sym_1247 (π a).aux_sym_4280 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AuxNs5425.aux_sym_4280 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact aux_iff_lem_853.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, aux_sym_3759, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := aux_eq_lem_4794 aux_sym_3759.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

end

import Proofs.MvPolynomial.MvpolySubfieldComplexDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff5
import Proofs.Polynomial.PolyRingHomAlgHom5
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankLe2
import Proofs.Scheme.SchemeMvpolyIdealMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.aux_sym_8411
open aux_sym_9078.F aux_sym_3620.AuxNs317 aux_sym_3620.aux_sym_4146 MvPolynomial IntermediateField
open aux_sym_9078 (aux_sym_5591)

def AuxNs2338 (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  AuxStruct27 (adjoin ℚ (Set.range t)) D K
def aux_sym_7932 (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def aux_sym_991 (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem AuxNs2338.aux_lem_601 (h : AuxNs2338 D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem AuxNs2338.aux_sym_233 (h : AuxNs2338 D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem complex_subset_lem_5 : (K : Set ℂ) ⊆ aux_sym_7932 K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem le_of_complex_lem_56 (s : Fin w → ℂ) : K ≤ aux_sym_991 K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem mem_of_complex_lem_114 (s : Fin w → ℂ) (i) : s i ∈ aux_sym_991 K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem of_complex_lem_437 [Countable K] (s : Fin w → ℂ) : Countable (aux_sym_991 K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem iff_of_complex_lem_46 {s : Fin w → ℂ} : AlgebraicIndependent (aux_sym_7932 K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem of_intermediate_field_complex_lem_3 (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : AuxStruct27 A z (aux_sym_991 K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := aux_sym_1871 (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem of_subfield_complex_lem_13 {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : AuxStruct27 A n E) (h' : AuxStruct27 E d B) :
    AuxStruct27 A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem complex_exists_lem_10 (hK : AuxNs2338 D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ AuxStruct27 (adjoin ℚ (Set.range b)) (D * z) (aux_sym_991 K ζ s) := by
  obtain ⟨r, t, ht, aux_sym_9582, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact aux_sym_9582 i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    of_intermediate_field_complex_lem_3 hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem of_complex_lem_831 {a b y z : κ → ℂ} (hy : aux_sym_5591 a y) (hz : aux_sym_5591 b z) (hyz : aux_sym_5591 y z) : aux_sym_5591 a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem of_subfield_complex_lem_16 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : AuxNs823 E d x) (hp : aux_sym_5591 x y) : AuxNs823 E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact aux_sym_122.of_subfield_complex_lem_4 (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : aux_sym_4831) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {aux_sym_1043 : Set A → Prop}
  {sp : A → Set A} {AuxStruct232 : Set A → ℕ → Prop} (hM : AuxNs400 X θ 𝒯) (hS : Spec X θ aux_sym_1043 sp AuxStruct232 ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : AuxNs2338 D K) {δ : ℕ} {V : Set A} (hV : AuxNs6792 X θ K δ V)
include f hM

theorem aux_le_lem_110 {W : Set A} (hW : auxDef_14139 X (aux_sym_4243 θ) W) : dim X (aux_sym_4243 θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.fld_1818 A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.fld_917 κ _ (((f.fld_710 A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem aux_lem_24541 {W : Set A} (hW : auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W) : ∃ p ∈ X, aux_decl_367 X θ (aux_sym_7932 K) p = W := by
  have := hK.aux_lem_601
  have hac := complex_of_subfield_lem K
  have hN := f.fld_1254 A X (aux_sym_4243 θ) (f.fld_1818 A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, h_step_44610⟩ := (f.fld_1557 A κ X θ 𝒯 hM).1 W (aux_sym_7932 K) hW.1 (Set.countable_coe_iff.mp (complex_of_subfield_lem_5 K))
  have hpX : p ∈ X := (h_step_44610 hpW).1
  have hsub := ((f.fld_1557 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (aux_sym_7932 K) hac p hpX).1
  have h_step_9506 := ((f.fld_2746 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.1 (aux_sym_7932 K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun aux_sym_8036 => ?_⟩
  have hlt : W ⊂ aux_decl_367 X θ (aux_sym_7932 K) p := lt_of_le_of_ne h_step_44610 (Ne.symm aux_sym_8036)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, h_step_43910⟩ := hV.aux_decl_184 complex_subset_lem_5
    have hp := hW.2.1 hpW
    rw [h_step_43910] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [h_step_9506 W hpW h_step_44610, h_step_9506 _ (h_step_44610 hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, AuxNs823 ⊥ d (θ p) → ∃ N ≤ b * d ^ b, AuxStruct232 (sp p) N)
  (hO : finsetCardDef_51 X θ sp AuxStruct232 (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem aux_sym_296 {p : A} (hp : p ∈ X) (hW : auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V (aux_decl_367 X θ (aux_sym_7932 K) p)) (hw : dim X (aux_sym_4243 θ) (aux_decl_367 X θ (aux_sym_7932 K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : aux_sym_138 θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ AuxNs156 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      AuxNs823 (aux_sym_991 K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, AuxStruct232 (sp p) N := by
  classical
  subst hw hj
  have := hK.aux_lem_601
  have hac := complex_of_subfield_lem K
  obtain ⟨r, t, ht, hG⟩ := complex_exists_lem_10 hK hz hζ hs
  have h_step_54076 : ∀ d, ∀ q ∈ X, AuxNs823 (aux_sym_991 K ζ (aux_sym_138 θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, AuxStruct232 (sp q) N :=
    fun d q hq h_step_49406 => aux_sym_122.aux_lem_28396 f.fld_710 f.fld_560 f.fld_1557 hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (of_subfield_complex_lem_13 (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).aux_decl_366
      exact AuxNs54.spec f.fld_216 ht x _ G aux_sym_8407 aux_sym_6691 h2 h3) hq h_step_49406
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (aux_sym_138 θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.fld_1965 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS (aux_sym_7932 K) (complex_of_subfield_lem_5 K) hac V (hV.aux_decl_184 complex_subset_lem_5) p hp hW c₀ j hc
    (iff_of_complex_lem_46.2 hs)
  have h_step_20269 : ∀ c, aux_sym_138 θ c₀ p c ∈ algebraicClosure (aux_sym_991 K ζ (aux_sym_138 θ c₀ p ∘ j)) ℂ := fun c => by
    refine complex_mem_of_subfield_lem (K := aux_sym_7932 K) _
      (fun k hk => aux_lem_18188 (le_of_complex_lem_56 _) (mem_algebraicClosure_iff.1 hk)) (mem_of_complex_lem_114 _) (iff_of_complex_lem_46.2 hs) _ fun hi => ?_
    have hle := ((((f.fld_1557 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (aux_sym_7932 K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, h_step_25623, h_step_15412, hpd, h_step_29797⟩ := (f.fld_2850 _ (of_complex_lem_437 (aux_sym_138 θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← aux_sym_122.eq_of_complex_lem_428 hc]
    exact mem_algebraicClosure_iff.1 (div_mem (h_step_20269 c) (h_step_20269 c₁))
  have h_step_32120 : ∀ i, σ i ζ = ζ := fun i => h_step_25623 i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq h_step_44459 using fun i => hS.aux_sym_7594 (σ i) (h_step_32120 i) p hp
  have hqV := fun i => ((((f.fld_2746 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.2 (σ i) (h_step_32120 i)).2 p (q i) (hq i)).2 _ (h_step_25623 i)).2 _
    ((hV.aux_sym_124 _ (le_of_complex_lem_56 _) c₀ j _ (mem_of_complex_lem_114 _)).aux_decl_184 subset_rfl)
  have hinj : ∀ i i', aux_sym_5591 (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    h_step_29797 i i' (of_complex_lem_831 (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have aux_sym_4142 : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.aux_sym_233
  have h_step_12493 : d ≤ d₀ := hd d (by
    have := hO _ (hV.aux_sym_124 ⊤ (Set.subset_univ _) c₀ j (aux_sym_138 θ c₀ p ∘ j) fun _ => trivial) (dim X (aux_sym_4243 θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, h_step_44459 i, h_step_54076 d _ (hq i).2.1 (of_subfield_complex_lem_16 (h_step_15412 i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans h_step_12493, a3⟩, h_step_54076 d₀ p hp ⟨L, a1, a2.trans h_step_12493, a3⟩⟩

theorem mvpoly_complex_ne_zero_lem_41 {W : Set A} (hW : auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W) (hw : dim X (aux_sym_4243 θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ AuxNs781 K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, AuxStruct232 (sp p) N := by
  have hle := aux_le_lem_110 f hM hW.1
  obtain ⟨p, hp, rfl⟩ := aux_lem_24541 f hM hS hK hV hW
  have hac := complex_of_subfield_lem K
  have aux_sym_2060 : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (aux_sym_138 θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.fld_1557 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (aux_sym_7932 K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => iff_of_complex_lem_46.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.fld_2746 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.1 (aux_sym_7932 K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, aux_sym_1252⟩ := aux_ne_zero_lem_520 (A := K) (n := z * d₀) (aux_sym_138 θ (c 0) p) (aux_sym_2060 _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (aux_sym_296 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact of_subfield_complex_lem_13 (of_intermediate_field_complex_lem_3 hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_lem_83 R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← aux_sym_122.eval_iff_of_mvpoly_complex_lem_2 (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← aux_sym_1252, ← aux_sym_838]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, aux_sym_838, aux_sym_2364⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, aux_sym_838.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, aux_sym_838.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact complex_subset_lem_5 (Subtype.prop _), rfl⟩ aux_sym_2364
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := aux_sym_2060 c₀ hc
    exact (aux_sym_296 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem card_le_of_finset_lem_3 {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (h_step_2388 : ∀ W ∈ 𝒮, auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.aux_lem_601
  have hD := hK.aux_sym_233
  have hac := complex_of_subfield_lem K
  have hKc : Countable (aux_sym_7932 K) := complex_of_subfield_lem_5 K
  have h_step_21185 : ζ ∈ aux_sym_7932 K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have h_step_9506 := (f.fld_2746 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.2
  choose tt h_step_36891 using (f.fld_1436 _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      aux_decl_367 X θ (aux_sym_7932 K) p = W ∧ dim X (aux_sym_4243 θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ AuxNs156 X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, AuxStruct232 (sp p) N := fun ⟨W, hW⟩ => by
    have hW := h_step_2388 W hW
    obtain ⟨p, hp, e⟩ := aux_lem_24541 f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.fld_1557 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (aux_sym_7932 K) hac p hp).2 c₀ hc).2 (dim X (aux_sym_4243 θ) W)).1
      (by rw [e])
    obtain ⟨σ, h_step_45491, h_step_44830⟩ := (f.fld_2850 _ hKc).1 _ _ _ hj (h_step_36891 _)
    obtain ⟨p', hconj, -⟩ := hS.aux_sym_7594 σ (h_step_45491 ζ h_step_21185) p hp
    have e' := (((h_step_9506 σ (h_step_45491 ζ h_step_21185)).2 p p' hconj).2 _ h_step_45491).1.trans e
    obtain ⟨-, hp', a, ha, aux_sym_5649⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun aux_sym_5649 c
    have h1 := aux_sym_296 f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← h_step_44830 i]
        simp only [Function.comp_apply, aux_sym_138, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (iff_of_complex_lem_46.1 (h_step_36891 _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (aux_le_lem_110 f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (aux_le_lem_110 f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 using key
  have hinj : ∀ W W', aux_sym_5591 (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← aux_sym_5555, ← aux_sym_5555]
    exact (((h_step_9506 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨aux_sym_5336 W, aux_sym_5336 W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.aux_sym_124 ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨aux_sym_9236 W, aux_sym_3657 W, aux_sym_7150 W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ aux_sym_4183 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end aux_sym_3620.aux_sym_8411

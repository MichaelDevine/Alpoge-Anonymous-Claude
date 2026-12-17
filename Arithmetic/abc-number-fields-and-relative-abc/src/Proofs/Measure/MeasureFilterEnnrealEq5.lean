module

public import Proofs.Measure.MeasureMatrixFilter3
public import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_3844
open aux_sym_10020
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : aux_sym_3844.{u} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {ι : Type} [Fintype ι]

theorem aux_eq_lem_5989 (h : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A) (A B : M.Sub ι) :
    AuxStruct315.aux_decl_247 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = AuxStruct315.aux_decl_247 A B := by
  change aux_sym_6360 (M := N) (φ.app ι A ⊔ φ.app ι B) - aux_sym_6360 (M := N) (φ.app ι A ⊓ φ.app ι B) = aux_sym_6360 (A ⊔ B) - aux_sym_6360 (A ⊓ B)
  rw [← φ.aux_sym_1511, ← φ.aux_eq_lem_2067, h, h]

theorem aux_injective_lem_88 (h : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A) : Function.Injective (φ.app ι) :=
  fun A B e => AuxStruct315.aux_eq_lem_553 (L := M.Sub ι) (by rw [← aux_eq_lem_5989 φ h, e, AuxStruct315.aux_sym_5233])

theorem i_sup_eq_lem_26 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.eq_of_finset_lem_314 _ A

theorem aux_eq_lem_2181 {ψ : M.toAuxStruct26.Hom N.toAuxStruct26} {𝒰 : Set (M.Sub Unit)} (hgen : M.aux_sym_995 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A) (hψ : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine AuxStruct315.aux_eq_lem_553 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [aux_eq_lem_5989 φ hφ, φ.aux_eq_lem_9532 h hB, aux_eq_lem_5989 ψ hψ, AuxStruct315.aux_eq_lem_10867 B] at aux_sym_9805
  linarith

variable (h : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
theorem aux_eq_lem_5471 (x y : M.F) : aux_sym_6129 (aux_decl_926 φ h x) (aux_decl_926 φ h y) = aux_sym_6129 x y := aux_eq_lem_12199 (aux_lem_16599 φ h) (aux_eq_zero_lem_1355 φ h) x y
theorem aux_eq_lem_761 (x : M.F) : (aux_decl_926 φ h x).aux_sym_181 = x.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ x
theorem aux_iff_lem_1520 {x y : M.F} : aux_sym_6440.aux_sym_9799 (aux_decl_926 φ h x) (aux_decl_926 φ h y) ↔ aux_sym_6440.aux_sym_9799 x y := by
  rw [aux_sym_6440.aux_sym_9799, aux_sym_6440.aux_sym_9799, ← aux_sym_1736, ← aux_eq_zero_lem_1355 φ h, (aux_lem_16599 φ h).injective.eq_iff]
theorem aux_lem_13510 {n n' x : M.F} (o : aux_sym_6440.aux_sym_9799 n n') (k : aux_sym_6440.AuxNs5301 n n' x) :
    aux_sym_6440.AuxNs5301 (aux_decl_926 φ h n) (aux_decl_926 φ h n') (aux_decl_926 φ h x) := by
  rw [((aux_iff_lem_1520 φ h).2 o).aux_sym_6701, aux_eq_lem_5471, aux_eq_lem_5471]
  exact (o.aux_sym_6701 x).1 k

theorem aux_eq_lem_2968 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, aux_decl_926 φ h x = y := by
  choose s hs using hy
  have inj := aux_injective_lem_88 φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.aux_eq_lem_2067, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have aux_sym_10973 : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [aux_eq_lem_4150, h, one_mul, le_refl]
  have h_step_49808 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, aux_eq_lem_4150, aux_eq_lem_4150, h]
  have aux_sym_10508 : aux_sym_4249.aux_sym_127 (M.Sub Unit) = aux_sym_4249.aux_sym_127 (N.Sub Unit) := by
    rw [aux_sym_4249.aux_sym_127, aux_sym_4249.aux_sym_127, aux_eq_lem_4150, aux_eq_lem_4150, ← h, φ.aux_eq_lem_15408]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, aux_sym_6440.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', aux_sym_7861.i_inf_eq_lem_5 (L' := N.Sub Unit) mono aux_sym_10973 dir]
    simp only [hs]
  · rw [aux_sym_7861.i_sup_eq_lem_24 (L' := N.Sub Unit) mono aux_sym_10973 anti.directed_le, φ.aux_eq_lem_15408]
    simp only [hs]
    exact y.top
  · rw [aux_sym_7861.i_inf_eq_lem_5 (L' := N.Sub Unit) mono aux_sym_10973 anti.directed_ge, φ.aux_sym_7875]
    simp only [hs]
    exact y.bot
  · simpa only [h_step_49808] using y.integrable_fld
  · simpa only [h_step_49808, aux_sym_10508] using y.integrable_fld_2
end Isometric

section Gen
variable (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem aux_eq_lem_9667 (A : (M.gen 𝒰).Sub ι) : aux_sym_6360 (M := M) ((M.auxDef_11972 𝒰).app ι A) = aux_sym_6360 A := rfl
theorem aux_iff_lem_470 {A : M.Sub ι} : A ∈ Set.range ((M.auxDef_11972 𝒰).app ι) ↔ A ∈ M.aux_sym_995 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem aux_mem_lem_811 {A : M.Sub ι} (h : AuxStruct26.AuxNs457 𝒰 ι A) : A ∈ M.aux_sym_995 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [AuxStruct315.aux_sym_5233]⟩

variable {M 𝒰}
theorem aux_eq_lem_12122 {N : aux_sym_3844.{u} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : AuxStruct26.AuxNs457 𝒰 ι B) :
    ∃ A, AuxStruct26.AuxNs457 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.aux_sym_7875⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.aux_eq_lem_2067 A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.aux_sym_1511 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.aux_sym_2216 t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.matrix_fld_24 t A⟩

theorem aux_eq_lem_6981 {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.auxDef_11972 𝒰).app Unit V = U) :
    (M.gen 𝒰).aux_sym_995 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.aux_iff_lem_470 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := aux_eq_lem_12122 (M.auxDef_11972 𝒰) h hB
  exact ⟨B', hB', by rwa [aux_eq_lem_5989 _ (M.aux_eq_lem_9667 𝒰)] at d⟩
end Gen

end aux_sym_4249.aux_sym_3844

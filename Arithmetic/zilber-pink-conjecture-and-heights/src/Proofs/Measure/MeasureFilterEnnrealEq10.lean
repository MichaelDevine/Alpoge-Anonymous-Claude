module

public import Proofs.Measure.MeasureMatrixFilter15
public import Proofs.Measure.MeasureIntegrableIntegralLe42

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
  unfold AuxStruct315.aux_decl_247
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, aux_eq_lem_4150, aux_eq_lem_4150, h, h,
    aux_eq_lem_4150, aux_eq_lem_4150]

theorem aux_injective_lem_88 (h : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A) :
    Function.Injective (φ.app ι) := fun A B e =>
  AuxStruct315.aux_eq_lem_553 (by rw [← aux_eq_lem_5989 φ h, e, AuxStruct315.aux_sym_5233])

theorem i_sup_eq_lem_26 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem aux_eq_lem_2181 {ψ : M.toAuxStruct26.Hom N.toAuxStruct26} {𝒰 : Set (M.Sub Unit)} (hgen : M.aux_sym_995 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_6360 A)
    (hψ : ∀ A : M.Sub ι, aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, AuxStruct26.AuxNs457 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.aux_sym_2216, ψ.aux_sym_2216, ha]
    | comap t _ ha => rw [φ.matrix_fld_24, ψ.matrix_fld_24, ha]
  have hA : A ∈ M.aux_sym_995 𝒰 ι := hgen ▸ Set.mem_univ A
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := AuxStruct315.aux_le_lem_7107 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [aux_eq_lem_5989 φ hφ, hw hB, aux_eq_lem_5989 ψ hψ, AuxStruct315.aux_eq_lem_10867 B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)

theorem aux_eq_lem_5471 (x y : M.F) : aux_sym_6129 (aux_decl_926 φ h x) (aux_decl_926 φ h y) = aux_sym_6129 x y := aux_eq_lem_15852 φ h x y

theorem aux_eq_lem_761 (x : M.F) : (aux_decl_926 φ h x).aux_sym_181 = x.aux_sym_181 := by
  simp only [aux_sym_6440.aux_sym_181, aux_eq_lem_3425]

theorem aux_iff_lem_1520 {x y : M.F} : aux_sym_6440.aux_sym_9799 (aux_decl_926 φ h x) (aux_decl_926 φ h y) ↔ aux_sym_6440.aux_sym_9799 x y := by
  unfold aux_sym_6440.aux_sym_9799
  rw [← aux_sym_1736, ← aux_eq_zero_lem_1355 φ h]
  exact (aux_lem_16599 φ h).injective.eq_iff

private theorem aux_lem_15056 (S : M.Sub Unit) : aux_sym_6440.aux_sym_294 (φ.app Unit S) = aux_decl_926 φ h (aux_sym_6440.aux_sym_294 S) :=
  by unfold aux_decl_926; rw [aux_sym_6440.aux_eq_lem_1166]; rfl

theorem aux_lem_13510 {n n' x : M.F} (o : aux_sym_6440.aux_sym_9799 n n') (k : aux_sym_6440.AuxNs5301 n n' x) :
    aux_sym_6440.AuxNs5301 (aux_decl_926 φ h n) (aux_decl_926 φ h n') (aux_decl_926 φ h x) := by
  intro a
  have aux_sym_5702 := k a
  unfold aux_sym_6440.AuxNs6352 at aux_sym_5702 ⊢
  rw [aux_eq_lem_13902, aux_lem_15056 φ h, aux_eq_lem_5471, aux_eq_lem_5471]
  exact aux_sym_5702

theorem aux_eq_lem_2968 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, aux_decl_926 φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := aux_injective_lem_88 φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have aux_sym_6589 : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, aux_eq_lem_4150, aux_eq_lem_4150, h]
  have hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = aux_sym_4249.aux_sym_127 (N.Sub Unit) := by
    unfold aux_sym_4249.aux_sym_127
    rw [aux_eq_lem_4150, aux_eq_lem_4150, ← h, TopHomClass.map_top]
  have hs : AuxNs639 g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      integrable_fld := by simp only [aux_sym_6589]; exact y.integrable_fld
      integrable_fld_2 := by simp only [aux_sym_6589, hm]; exact y.integrable_fld_2 }
  exact ⟨aux_sym_6440.aux_decl_157 g hs, aux_sym_6440.ext (funext fun a => by rw [aux_eq_lem_13902]; exact hg a)⟩
end Isometric

section Gen
variable (M : aux_sym_3844.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem aux_eq_lem_9667 (A : (M.gen 𝒰).Sub ι) : aux_sym_6360 (M := M) ((M.auxDef_11972 𝒰).app ι A) = aux_sym_6360 A := rfl

theorem aux_iff_lem_470 {A : M.Sub ι} :
    A ∈ Set.range ((M.auxDef_11972 𝒰).app ι) ↔ A ∈ M.aux_sym_995 𝒰 ι := by
  rw [aux_sym_2990]

theorem aux_mem_lem_811 {A : M.Sub ι} (h : AuxStruct26.AuxNs457 𝒰 ι A) : A ∈ M.aux_sym_995 𝒰 ι := aux_sym_7752 h

variable {M 𝒰}
theorem aux_eq_lem_12122 {N : aux_sym_3844.{u} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : AuxStruct26.AuxNs457 𝒰 ι B) : ∃ A, AuxStruct26.AuxNs457 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.aux_sym_2216 t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.aux_sym_254 t, .comap t hA, φ.matrix_fld_24 t A⟩

theorem aux_eq_lem_6981 {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.auxDef_11972 𝒰).app Unit V = U) :
    (M.gen 𝒰).aux_sym_995 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← aux_eq_lem_15176 (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine aux_sym_995.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (aux_lem_20558.aux_injective_lem_2 e) ▸ aux_sym_7752 (.gen hV)
end Gen

end aux_sym_4249.aux_sym_3844

module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.ZMod.ZmodPrimeNnreal41
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureZmodPrimeLe78
public import Proofs.Measure.MeasureZmodFilterLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

namespace GaloisNumberFieldNs46

theorem eq_of_zmod_lem_362 {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → aux_sym_1797 → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (h_step_32410 : i' ≠ j) (h_step_11210 : j' ≠ i) (s χ : ZMod m) :
    zmodDef_11 (zmodDef_11 E i' j' χ) i j s = zmodDef_11 (zmodDef_11 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [zmodDef_11, Function.update_of_ne hi'i.symm, Function.update_of_ne h_step_32410.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [zmodDef_11, Function.update_of_ne hi'i, Function.update_of_ne h_step_11210]
    · simp [zmodDef_11, Function.update_of_ne hα, Function.update_of_ne hα']

theorem eq_of_zmod_nnreal_lem_23 (w : aux_sym_9833.AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, AuxNs5949 n (b i)) {i j : ι} (hij : i ≠ j) (h_step_51704 : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hF : AuxNs2909 fun o α => F α o) :
    w.aux_decl_413 P n b (zmodDef_11 F i j χ) = w.aux_decl_413 P n b F := by
  have key := aux_sym_9833.AuxNs1686.zmod_lem_109 w P h7 hb hij 0 (fun m μ _ => by simp [h_step_51704]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [zmodDef_11]
  · simp [zmodDef_11, Function.update_of_ne h]

def aux_sym_3825 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → aux_sym_1797 → ZMod m) (j : κ)
    (aux_sym_5829 : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → aux_sym_1797 → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ aux_sym_5829 then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem eq_of_zmod_option_lem_4 (E : Option κ × G → aux_sym_1797 → ZMod m) (j : κ) (aux_sym_5829 : G) (c : G → ZMod m) :
    aux_sym_3825 E j aux_sym_5829 c ∅ = E := by
  funext i o
  simp [aux_sym_3825]

theorem eq_of_zmod_finset_lem_10 (E : Option κ × G → aux_sym_1797 → ZMod m) (j : κ) (aux_sym_5829 : G) (c : G → ZMod m) (S : Finset G) :
    aux_sym_3825 E j aux_sym_5829 c (insert aux_sym_5829 S) = aux_sym_3825 E j aux_sym_5829 c S := by
  funext i o
  simp only [aux_sym_3825, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem eq_of_zmod_finset_lem_12 (E : Option κ × G → aux_sym_1797 → ZMod m) (j : κ) (aux_sym_5829 : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (aux_sym_8854 : a ≠ aux_sym_5829) :
    aux_sym_3825 E j aux_sym_5829 c (insert a S) = zmodDef_11 (aux_sym_3825 E j aux_sym_5829 c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [zmodDef_11, aux_sym_3825, ha, aux_sym_8854]
  · rw [zmodDef_11, Function.update_of_ne hi]
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [aux_sym_3825, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem eq_of_zmod_nnreal_lem_20 (w : aux_sym_9833.AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, AuxNs5949 n (b i)) (j : κ) (aux_sym_5829 : G)
    (heq : ∀ τ', τ' ≠ aux_sym_5829 → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o) (S : Finset G) :
    (AuxNs2909 fun o i => aux_sym_3825 E j aux_sym_5829 c S i o) ∧ w.aux_decl_413 P n b (aux_sym_3825 E j aux_sym_5829 c S) = w.aux_decl_413 P n b E ∧
      ∀ x, w.aux_decl_413 P n b (zmodDef_11 (aux_sym_3825 E j aux_sym_5829 c S) (none, aux_sym_5829) (some j, aux_sym_5829) x) =
        w.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some j, aux_sym_5829) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have aux_sym_9320 : ((none : Option κ), aux_sym_5829) ≠ (some j, aux_sym_5829) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [eq_of_zmod_option_lem_4]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases aux_sym_8854 : a = aux_sym_5829
    · subst aux_sym_8854
      rw [eq_of_zmod_finset_lem_10]
      exact ih
    · rw [eq_of_zmod_finset_lem_12 E j aux_sym_5829 c ha aux_sym_8854]
      obtain ⟨hU, hM, hL⟩ := ih
      have aux_sym_8036 : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨aux_sym_9833.of_zmod_lem_68 aux_sym_8036 hU _, (eq_of_zmod_nnreal_lem_23 w h7 hb aux_sym_8036 (heq a aux_sym_8854) _ hU).trans hM, fun x => ?_⟩
      rw [eq_of_zmod_lem_362 _ (i := (none, aux_sym_5829)) (j := (some j, aux_sym_5829)) (by simpa using aux_sym_8854) (by simp) (by simp)]
      rw [eq_of_zmod_nnreal_lem_23 w h7 hb aux_sym_8036 (heq a aux_sym_8854) _ (aux_sym_9833.of_zmod_lem_68 aux_sym_9320 hU x)]
      exact hL x

end GaloisNumberFieldNs46

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_zmod_le_of_nnreal_lem_5 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ aux_sym_5829 → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, AuxNs5949 n (b i)) (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : w.algHomZmodDef_5 P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_6518 : Θ → 𝓞 L)
    (h_step_30784 : aux_sym_297 (fun o => aux_sym_6518 (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.aux_sym_3555 P n (aux_sym_5829 • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = aux_sym_5829 → E' i = E i) ∧
      w.aux_sym_345.aux_decl_413 P n b E' = w.aux_sym_345.aux_decl_413 P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E' (none, aux_sym_5829) (some (.inr j), aux_sym_5829) x) =
        w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) x)) ∧
      aux_sym_297 (fun o => zmodOptionDef_4 E' (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (some s) o ≠ w.aux_sym_3555 P n (aux_sym_5829 • aux_sym_6518 (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ aux_sym_5829 → aux_sym_297 (fun o => E' (none, τ'') o ≠ w.aux_sym_3555 P n (τ'' • aux_sym_6518 (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', aux_sym_297 (fun o => E' (some γ, τ'') o ≠ w.aux_sym_3555 P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have aux_sym_4735 : AuxNs2909 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := GaloisNumberFieldNs46.eq_of_zmod_nnreal_lem_20 w.aux_sym_345 h7 b hb (.inr j) aux_sym_5829 heq
    (fun τ'' => w.aux_sym_3555 P n (τ'' • u)) E aux_sym_4735 Finset.univ
  set E' := GaloisNumberFieldNs46.aux_sym_3825 E (.inr j) aux_sym_5829 (fun τ'' => w.aux_sym_3555 P n (τ'' • u)) Finset.univ with h_step_42058
  have h_step_43093 : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = aux_sym_5829 → E' i = E i := by
    intro i hi
    funext o
    rw [h_step_42058, GaloisNumberFieldNs46.aux_sym_3825, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have aux_sym_4717 : ∀ τ'', τ'' ≠ aux_sym_5829 → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.aux_sym_3555 P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [h_step_42058, GaloisNumberFieldNs46.aux_sym_3825, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.aux_sym_3555 P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.aux_sym_3555 P n (τ'' • V (some (.inr j)) o) →
      aux_sym_6518 (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.aux_sym_3555 P n (τ'' • u) * E (some (.inr j), τ'') o = w.aux_sym_3555 P n (τ'' • aux_sym_6518 (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.aux_eq_lem_5339 hP]
  have bound : ∀ τ'', aux_sym_297 (fun o => E (none, τ'') o + w.aux_sym_3555 P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.aux_sym_3555 P n (τ'' • aux_sym_6518 (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_2945 (hE.2 none τ'')
          (aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_3054 (hE.2 (some (.inr j)) τ'') h_step_30784) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.aux_sym_3555 P n (aux_sym_5829 • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, h_step_43093, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, aux_sym_5829) = E (none, aux_sym_5829) := h_step_43093 _ (Or.inr rfl)
    have h1 : E' (some (.inr j), aux_sym_5829) = E (some (.inr j), aux_sym_5829) := h_step_43093 _ (Or.inl (by simp))
    have hs : (((w.aux_sym_3555 P n (aux_sym_5829 • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.aux_sym_3555 P n (aux_sym_5829 • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [zmodOptionDef_4, Option.elim, h0, h1, hs]
    exact bound aux_sym_5829
  · intro τ'' hτ
    simp only [aux_sym_4717 τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [h_step_43093 (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end aux_sym_9833.Field.AuxNs305

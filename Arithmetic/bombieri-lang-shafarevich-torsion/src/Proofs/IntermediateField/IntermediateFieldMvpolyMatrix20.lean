import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyRingHomOptionEq
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5290
open MvPolynomial IntermediateField Set
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open aux_sym_4033.aux_sym_7037 (auxDef_11332 AuxNs153)

theorem aux_sym_2392 (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6) (aux_sym_5809 : AuxNs2186.auxDef_11003) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.algHomDef_225 := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, h_step_42547, aux_sym_10311, aux_sym_519, aux_sym_4779, z, q0, aux_sym_1323, aux_sym_9753, aux_sym_2212, aux_sym_638, e⟩ := pb
  obtain ⟨c1, c2⟩ := aux_sym_1916 k K φ ι y
  choose a₀ aux_sym_10896 using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (aux_sym_10896 l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have aux_sym_3644 : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have aux_sym_10448 : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [aux_sym_3644] at hq
  choose h_step_565 eη using fun o => aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_lem_15407 φ (hq o).2
  obtain rfl : η' = φ ∘ h_step_565 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ h_step_42547
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A aux_sym_10311
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B aux_sym_519
  rw [aux_sym_3644] at hη
  have top' : adjoin k (range h_step_565) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => aux_lem_13804 ((aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_10745 φ).1 (hη o)) _ (aux_sym_10448 h_step_565)))
  have aux_sym_2547 : ∀ j, ∃ w, AuxNs153 n (Sum.elim (algebraMap k K ∘ a₀) (h_step_565 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := aux_sym_638 j
    replace h : AuxNs153 n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (h_step_565 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := aux_sym_3644 (h_step_565 ∘ some) ▸ h
    choose w hw using aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_7262 φ h
    rw [← funext hw] at h
    exact ⟨w, (aux_sym_4033.aux_sym_7037.aux_sym_6164.aux_sym_196 φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w aux_sym_7274 hw using aux_sym_2547
  have h_step_55982 : IsTranscendenceBasis k (h_step_565 ∘ some) := aux_lem_18226 tb fun j => aux_lem_31339 (aux_sym_7274 j) _ (aux_sym_10448 _)
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ h_step_55982).1
  have aux_sym_7117 : (Matrix.of v).det = φ (aux_sym_7980 D (η ∘ .inr)) := by
    rw [aux_sym_7980, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (eq_of_derivation_lem_306 (aux_sym_7274 j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (aux_sym_4243.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, aux_eq_lem_3156] at aux_sym_1323
  rw [aux_eq_lem_3156] at q0 aux_sym_9753
  rw [aux_lem_7174] at z
  rw [aux_lem_7174, aux_lem_7174, aux_sym_7117, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨h_step_565, q₀, χ, A, B, i, D, top', aux_sym_4243, ((aux_sym_5809 k ℂ _).1 cl χ).1 aux_sym_4779, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 aux_sym_1323, (map_ne_zero _).1 aux_sym_9753,
    (map_eq_zero (φ.comp (algebraMap k K))).1 aux_sym_2212, φ.injective e⟩
end AuxNs2186.AuxNs5290

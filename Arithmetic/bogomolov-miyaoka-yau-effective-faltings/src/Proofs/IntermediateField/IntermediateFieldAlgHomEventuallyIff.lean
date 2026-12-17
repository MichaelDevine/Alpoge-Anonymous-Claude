import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module IntermediateField Filter WithZero
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586
open scoped Classical

namespace IntermediateFieldAlgHomNs2

theorem aux_lem_603 {K L : Type} [Field K] [Field L] [Algebra K L] (x : aux_sym_360 K L) (u : L) :
    x.aux_sym_61 u = 1 ↔ x.1 u ≤ exp (-1 : ℤ) ∧ ¬ x.1 u ≤ exp (-2 : ℤ) := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [aux_sym_360.aux_sym_61]
  · rw [x.aux_eq_lem_12141 h, exp_le_exp, exp_le_exp]
    omega

end IntermediateFieldAlgHomNs2

open IntermediateFieldAlgHomNs2 in
theorem aux_lem_13766 (_h : AuxStruct98) : AuxNs4949.intermediateFieldEventuallyDef := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M π x Δ _ hπ G
  choose u hu using hl.1 Δ.u
  choose w hw using fun i => hl.1 (Δ.w i)
  choose q hq using fun i a a' => he.1 (Δ.q i a a')
  choose z hz using fun j => hl.1 (Δ.z j)
  have fin := Set.finite_Icc (2 * g) (4 * g + 1)
  have aux_sym_9717 : ∀ j : ℕ, ((Δ.z j * Δ.u ^ j : M) : Ω) = ℓ fun k => z j k * u k ^ j := fun j => by
    push_cast
    rw [← hu, ← hz, ← map_pow, ← map_mul]
    rfl
  refine ⟨fun k => ⟨Δ.n, u k, fun i => w i k, fun i a a' => q i a a' k, fun j => z j k⟩, fun _ => rfl, hu.symm,
    ?_, fun m y b b' hb W => ?_⟩
  · obtain ⟨aux_sym_9003, aux_sym_6212⟩ := (aux_lem_603 _ _).1 G.ord
    rw [hπ.val x _ u _ hu.symm] at aux_sym_9003 aux_sym_6212
    have reg : ∀ i, ∀ᶠ k in 𝒰, (x k).1 (w i k) ≤ 1 := fun i =>
      (hπ.val x _ (w i) 0 (hw i).symm).1 (G.reg i)
    have sys : ∀ i, ∀ᶠ k in 𝒰, w i k = algebraMap (E k) (L k) ((x k).ev (w i k)) +
        u k * ∑ a, ∑ a', q i a a' k • (w a k * w a' k) := fun i => by
      have := congrArg (algebraMap M Ω) (G.sys i)
      simp only [map_add, map_mul, map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        hπ.ev x _ _ (hw i).symm, ← hq, hψ, IntermediateField.algebraMap_apply, ← hw, ← hu] at this
      simp only [← map_mul, ← map_sum, ← map_add] at this
      refine ((SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).1 this).mono fun k hk => ?_
      simpa [Algebra.smul_def, Finset.sum_apply] using hk
    have pole : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ᶠ k in 𝒰, z j k ∈ aux_sym_2217 (j • aux_sym_283 (x k)) ∧
        (z j k * u k ^ j ∈ Set.range fun i => w i k) ∧ (x k).ev (z j k * u k ^ j) = 1 := fun j hj => by
      obtain ⟨p1, ⟨i, p2⟩, aux_sym_838⟩ := G.pole j hj
      rw [hπ.ev x _ _ (aux_sym_9717 j), ← map_one e] at aux_sym_838
      filter_upwards [(hπ.pole x _ _ j (hz j).symm).1 p1,
        (SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).1 ((hw i).trans ((congrArg Subtype.val p2).trans (aux_sym_9717 j))), (SchemeIntermediateFieldNs6.aux_iff_lem_34 he).1 aux_sym_838]
        with k a b c using ⟨a, ⟨i, b⟩, c⟩
    filter_upwards [aux_sym_9003, Ultrafilter.eventually_not.2 aux_sym_6212, eventually_all.2 reg, eventually_all.2 sys,
      (eventually_all_finite fin).2 pole] with k a b c d f using ⟨(aux_lem_603 _ _).2 ⟨a, b⟩, c, d, f⟩
  · obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := W
    have a1 := fun i => hb _ (hπ.ev x _ _ (hw i).symm ▸ aux_sym_3055 i)
    have a2 := fun i a a' => hb (q i a a') ((hq i a a').symm ▸ aux_sym_2416 i a a')
    have a3 := fun j hj i => hb _ (hπ.ev (fun k => y k i) _ _ (hz j).symm ▸ aux_sym_9490 j hj i)
    filter_upwards [eventually_all.2 a1, eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 (a2 i a),
      (eventually_all_finite fin).2 fun j hj => eventually_all.2 (a3 j hj)] with k c1 c2 aux_sym_10146 using ⟨c1, c2, aux_sym_10146⟩

end aux_sym_5167.AuxNs99.AuxNs4949

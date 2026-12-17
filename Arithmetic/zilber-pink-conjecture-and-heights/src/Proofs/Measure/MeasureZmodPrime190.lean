module
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasureZmodPrime164
import Proofs.Measure.MeasureZmodPrime179
import Proofs.ZMod.AlgHomZmodPrime4
import Proofs.Measure.MeasureFilterDistEq10
import Proofs.ZMod.ZmodPrimeNnreal51
import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureZmodPrimeEq77

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

theorem zmod_nnreal_lem_3 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ} (h_step_12450 : Indep (aux_sym_352 E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, aux_sym_34 Z (y i)) (s : ℤ) :
    aux_sym_5944 p u (fun i => (zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (zmodPrimeNnrealDef_6 S n (a - aux_sym_6004 k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        zmodPrimeNnrealDef_6 S n (c + aux_sym_6004 k a c) E₂) ⊞₂ aux_sym_5944 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := aux_sym_5838.aux_injective_lem_112 (p := p) hu
  have hcard : (aux_sym_5838.aux_decl_114 p u).card = k := aux_sym_5838.card_eq_lem_126 hu
  have hw : ∀ i, y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) (aux_sym_5838.aux_sym_118 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => zmodNnrealDef_14 S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v)) (fun i => by rw [hw i, zmod_of_nnreal_lem_13 S ha hc hint hE]) s]
  have hk' : 3 ≤ (aux_sym_5838.aux_decl_114 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨
      (2 * μ / (aux_sym_5838.aux_decl_114 p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ aux_sym_5838.aux_decl_114 p u, aux_sym_34 Z (y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v)) := by
    intro v aux_sym_6589
    simp only [aux_sym_5838.aux_decl_114, Finset.mem_image, Finset.mem_univ, true_and] at aux_sym_6589
    obtain ⟨i, rfl⟩ := aux_sym_6589
    rw [hw i]
    exact hy i
  have hcs := nnreal_card_of_zmod_lem S hW ha hc hac hk' hd' hE h_step_12450 hyw (aux_sym_5838.aux_sym_118 p s)
  obtain ⟨ha', hc', hi'⟩ := card_le_of_nnreal_lem_8 (N := aux_sym_5838.aux_decl_114 p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v)) hw s]
  congr 2
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [eq_of_zmod_nnreal_lem_46 S (a - _), eq_of_zmod_nnreal_lem_46 S (c + _)]
  change zmodNnrealDef_14 S n (fun m => aux_sym_9833.aux_sym_23 p (a m - aux_sym_6004 k a c m)) (fun m => aux_sym_9833.aux_sym_23 p (c m + aux_sym_6004 k a c m))
    E₁ E₂ (aux_sym_5838.aux_sym_118 p s) = _
  rw [zmod_of_nnreal_lem_13 S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, eq_of_zmod_nnreal_lem_46 S (a - _), eq_of_zmod_nnreal_lem_46 S (c + _)]
  rfl

theorem zmod_nnreal_lem_2 (hW : auxDef_5356) (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : AuxNs2909 F) {Δ : Type} {Z : aux_sym_1797 → Δ} (h_step_12450 : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, aux_sym_34 Z (y i)) (s : ℤ) :
    aux_sym_5944 p u (fun i => aux_decl_413 S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • aux_decl_413 S n (Function.update (Function.update A α (A α - aux_sym_6004 k (A α) (A γ))) γ
          (A γ + aux_sym_6004 k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        aux_sym_5944 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := aux_sym_5838.aux_injective_lem_112 (p := p) hu
  have hcard : (aux_sym_5838.aux_decl_114 p u).card = k := aux_sym_5838.card_eq_lem_126 hu
  have hw : ∀ i, y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) (aux_sym_5838.aux_sym_118 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ aux_decl_165 p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => aux_decl_413 S n A (fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v))
    (fun i => by rw [hw i, zmod_of_nnreal_lem S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (aux_sym_5838.aux_decl_114 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ aux_decl_165 p, A α m μ = A γ m μ ∨
      (2 * μ / (aux_sym_5838.aux_decl_114 p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ aux_sym_5838.aux_decl_114 p u, aux_sym_34 Z (y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v)) := by
    intro v aux_sym_6589
    simp only [aux_sym_5838.aux_decl_114, Finset.mem_image, Finset.mem_univ, true_and] at aux_sym_6589
    obtain ⟨i, rfl⟩ := aux_sym_6589
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ aux_sym_5838.aux_decl_114 p u, v ≠ OnePoint.infty := by
    intro v aux_sym_6589
    simp only [aux_sym_5838.aux_decl_114, Finset.mem_image, Finset.mem_univ, true_and] at aux_sym_6589
    obtain ⟨i, rfl⟩ := aux_sym_6589
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := card_le_of_nnreal_lem_8 (N := aux_sym_5838.aux_decl_114 p u) hW (hA α) (hA γ) hac hk' hd'
  rw [zmod_nnreal_lem S hW hA hαγ hac hk' hd' hN hF h_step_12450 hyw (s : ZMod p),
    ← aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => y (Function.invFun (fun i => aux_sym_5838.aux_sym_118 p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := of_nnreal_lem_139 (a' := A α - aux_sym_6004 k (A α) (A γ))
    (c' := A γ + aux_sym_6004 k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [of_zmod_nnreal_lem_53 S hαγ _ _ (fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    of_zmod_nnreal_lem_53 S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    zmod_of_nnreal_lem S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end aux_sym_9833.Cone

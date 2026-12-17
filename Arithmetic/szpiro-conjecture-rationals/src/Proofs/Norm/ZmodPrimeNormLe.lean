module
public import Proofs.ZMod.ZmodPrimeNnreal4
import Proofs.Measure.MeasureMatrixRingHom2
import Proofs.Finset.SubgroupNnrealFinset
import Proofs.Measure.MeasurableMeasureIntegralLt3

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3996
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {γ γ' : ℝ → ℝ≥0}

theorem aux_sym_385 (h : aux_sym_8188 p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, aux_sym_6910⟩ := h.1.aux_lem_57
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact aux_sym_6910 μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem sum_mem_of_finset_lem_44 {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (aux_sym_1797 → Γ) → W.M.F} {Z : aux_sym_1797 → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, AuxNs1023 0 x Z (f l) y) :
    AuxNs1023 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨h_step_42058, aux_sym_6283⟩ := AuxNs6234.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ h_step_42058 aux_sym_6283)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : aux_sym_10109 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → aux_sym_1797 → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem aux_lem_6546 (hγ : aux_sym_8188 p γ) (hi : i ≤ n) (E : aux_sym_1797 → ZMod (p ^ n)) : Cone (S.aux_sym_1281 n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem of_zmod_lem_15 (E : aux_sym_1797 → ZMod (p ^ n)) : Cone (S.aux_sym_1281 n E) (aux_sym_9505 W E) := .gen (.inr (.inr rfl))

variable (aux_sym_5944 : AuxNs2909 fun ω l => Z l ω)
include aux_sym_5944

theorem finset_sum_eq_lem_73 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.aux_sym_1281 n (Z l)) (x l)) (hy : ∀ l, Cone (S.aux_sym_1281 n (Z l)) (y l)) :
    aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ y) = ∑ l, aux_sym_6129 (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, aux_sym_8686⟩ := S.eq_zero_of_zmod_lem_25 aux_sym_5944
  rw [flat.sum_eq_lem_423 (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => aux_sym_8686 l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem finset_sum_lem_12 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    aux_sym_6129 (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) (aux_sym_4518 Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      integralPrimeNnrealDef p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [finset_sum_eq_lem_73 S aux_sym_5944 (fun l => aux_lem_6546 S hγ (hj l) _) fun l => aux_lem_6546 S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((aux_iff_lem_1763.1 aux_sym_5944).1 l)

theorem finset_sum_lem_4 (hγ : aux_sym_8188 p γ) (hj : ∀ l, j l ≤ n) :
    aux_sym_6129 (aux_sym_9505 W fun ω l => Z l ω) (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) = integralPrimeNnrealDef_3 p γ * ∑ l, (j l : ℝ) := by
  rw [eq_of_finset_lem_384 aux_sym_5944 Finset.univ fun _ _ => by simp [funext_iff],
    finset_sum_eq_lem_73 S aux_sym_5944 (fun l => of_zmod_lem_15 S _) fun l => aux_lem_6546 S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.aux_sym_3703 hγ (hj l) ((aux_iff_lem_1763.1 aux_sym_5944).1 l)

theorem finset_lem_8 (hγ : aux_sym_8188 p γ) (hj : ∀ l, j l ≤ n) : AuxNs3846 (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    aux_sym_34 (fun ω l => Z l ω) (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.eq_zero_of_zmod_lem_25 aux_sym_5944
  hN _ (flat.aux_mem_lem_868 fun l _ => mem l _ (aux_lem_6546 S hγ (hj l) _))

theorem finset_lem_21 (hγ : aux_sym_8188 p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) =
      aux_sym_4518 Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.eq_zero_of_zmod_lem_25 aux_sym_5944
  flat.finset_eq_lem_158 e (fun l => mem l _ (aux_lem_6546 S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.aux_sym_478 hγ ((aux_iff_lem_1763.1 aux_sym_5944).1 l)]

theorem finset_of_zmod_lem_6 (hγ : aux_sym_8188 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : AuxNs1023 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (aux_sym_4518 Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.eq_zero_of_zmod_lem_25 aux_sym_5944
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (aux_lem_6546 S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), eq_of_finset_lem_289 flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine AuxNs1023.box (S.aux_sym_10068 hγ hi) (hN _ (mem' l)).2 (hN _ (flat.aux_mem_lem_868 fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.zmod_lem_141 hγ hi (hj l) (by omega) χ E (Z l) (aux_sym_3104.2 ⟨hE, (aux_iff_lem_1763.1 aux_sym_5944).1 l,
    ind.mono (AuxNs6234.aux_lem_22342 E) fun _ _ e => congrFun e l⟩)

theorem finset_sum_le_of_zmod_lem_5 (hγ : aux_sym_8188 p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : AuxNs2909 fun ω => ∑ l, c l * Z l ω) :
    i * integralPrimeNnrealDef p γ γ ≤ aux_sym_6129 (S.G γ n i fun ω => ∑ l, c l * Z l ω) (aux_sym_4518 Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, aux_sym_6910⟩ := aux_sym_385 hγ
  have key := le_of_nnreal_lem_94 (S.aux_sym_10068 hγ hi) (S.aux_sym_9613 hγ aux_sym_6910 hi) aux_sym_5944.1 (f := fun z => ∑ l, c l * z l) hA
    (finset_lem_8 S aux_sym_5944 hγ hj).2 (sum_mem_of_finset_lem_44 fun l _ => finset_of_zmod_lem_6 S aux_sym_5944 hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, aux_sym_2604] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end aux_sym_4249.AuxNs4096.AuxNs3996

module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.ZMod.ZmodPrimeNnreal37
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegrable142
public import Proofs.Measure.MeasureMatrixZmodEq20
public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace AuxNs2972

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem aux_eq_lem_11881 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.aux_sym_1281 n E) x) (hx' : Cone (S.aux_sym_1281 n E) x') (hy : Cone (S.aux_sym_1281 n E') y)
    (hy' : Cone (S.aux_sym_1281 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  have sub := (S.aux_lem_5543 h₁).2
  have sub' := (S.aux_lem_5543 h₂).2
  exact (dist_eq_lem_155 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem aux_sym_9039 (hγ : aux_sym_8188 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b)) (s' : AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n a') (S.aux_sym_215 γ n b')) :
    AuxNs4970.AuxStruct242 κ (S.aux_sym_215 γ n (a + a')) (S.aux_sym_215 γ n (b + b')) := fun E E' hE => by
  have h_step_42058 := AuxNs4970.of_zmod_lem_22 hE κ
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 h_step_42058).1
  have m := fun {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) => S.aux_sym_1865 hγ hE
  rw [S.eq_of_nnreal_lem_528 hγ h₃, S.eq_of_nnreal_lem_528 hγ h₁, S.eq_of_nnreal_lem_528 hγ h₂, aux_eq_lem_11881 S h_step_42058 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    aux_eq_lem_11881 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem zmod_of_nnreal_lem_3 (hγ : aux_sym_8188 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, aux_sym_5807 a (k + i) ≤ aux_sym_5807 b k) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b) := by
  have single : ∀ (j : Fin n) t E, AuxNs2909 E →
      S.aux_sym_215 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.eq_of_nnreal_lem_56 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine AuxNs4970.of_nnreal_lem_295 (ι := Unit) i
    (P := fun A B => AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.aux_sym_215 γ n fun k => A ((), k))
      (S.aux_sym_215 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => aux_sym_9039 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.aux_lem_1866 γ _).trans (S.aux_lem_1866 γ _).symm)
  · have gen := (S.zmod_lem_141 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.aux_sym_478 hγ hE]
    exact (S.aux_lem_1866 γ E).trans (aux_sym_10020.eq_zero_of_nnreal_lem t).symm
  · exact ((S.zmod_lem_141 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem aux_lem_15607 (hγ : aux_sym_8188 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.aux_sym_113 γ n E a = (S.aux_sym_215 γ n (fun j => a (α, j)) (E α) ⊞₂ S.aux_sym_215 γ n (fun j => a (β, j)) (E β)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase β) fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.eq_zero_of_zmod_lem_25 hE
  flat.finset_eq_lem_94 (u := fun δ => S.aux_sym_215 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.aux_sym_1865 hγ ((aux_iff_lem_1763.1 hE).1 δ) _)

end AuxNs2972

theorem aux_lem_24222 : AuxNs2972 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := of_measurable_lem_2 (p := p) hU.measurableSet hI
  have aux_sym_2698 : AuxNs2909 fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using AuxNs4970.aux_lem_19530 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [AuxNs2972.aux_lem_15607 S hγ aux_sym_2698 e, AuxNs2972.aux_lem_15607 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, AuxNs2972.zmod_of_nnreal_lem_3 S hγ i χ hl _ _ (AuxNs4970.aux_lem_21941 hE e)]
  refine congrArg _ (aux_eq_lem_11186 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end aux_sym_10207.AuxNs2450.AuxNs4129

module

public import Proofs.Metric.ZmodPrimeDist25
public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodPrime66
public import Proofs.Measure.MeasurableMatrixZmod
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.ZMod.AlgHomZmodPrime3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

open Classical in
theorem zmod_finset_of_nnreal_lem_4 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, aux_sym_9833.AuxNs5949 n (b β))
    (hc : ∀ β, aux_sym_9833.AuxNs5949 n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_decl_165 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      w.aux_decl_413 P n (fun x : 𝔅 × Fin (r + 1) => (a • nnrealDef_146 r (b x.1) (c x.1)) x.2)
        fun x ω => aux_sym_8814 (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    aux_sym_10283 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
        (((s : aux_sym_7243 P)) : OnePoint (aux_sym_7243 P)) =
      w.aux_decl_413 P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • nnrealDef_140 r a (b x.1) (c x.1)) x.2)
        fun x ω => aux_sym_8814 ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have h_step_9506 : 3 < (P : ℕ) := by omega
  have aux_sym_1515 : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have h_step_48520 : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [aux_sym_1515] at this
    exact Fin.ext (by omega)
  have h_step_55273 : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply h_step_48520
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) t with hX
  have h_step_37400 : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = (w.core P).aux_decl_62 (X (cc v)) := by
    intro v
    rw [hz v]
    exact MeasurableMatrixNs.zmod_finset_lem_3 w P h7 aux_sym_5944 _ (fun β => MeasurableMatrixNs.of_nnreal_lem_409 a (hb β) (hc β)) (cc v)
  have h1 : aux_sym_10283 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
      z (((s : aux_sym_7243 P)) : OnePoint (aux_sym_7243 P)) = aux_sym_4249.aux_sym_1256.aux_sym_5944 (P : ℕ) cc (fun v => (w.core P).aux_decl_62 (X (cc v))) s := by
    unfold aux_sym_4249.aux_sym_1256.aux_sym_5944
    apply aux_eq_lem_12947
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = ((((i.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, h_step_37400 i]
    have hi : hex.choose = i := h_step_55273 (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := aux_sym_9833.eq_of_zmod_lem_85 (w.core P) cc h_step_55273 (fun v => X (cc v)) s
  have h_step_34090 : aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114, aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : aux_sym_4249.aux_sym_1256.aux_sym_5944 (P : ℕ) cc (fun v => X (cc v)) s =
      aux_sym_312 (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (zmodDef_279 v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [aux_sym_4249.aux_sym_1256.aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => X (zmodDef_279 v)) (fun i => ?_) s, h_step_34090]
    all_goals first
      | rfl
      | (show X (zmodDef_279 (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [aux_sym_1515 i])
  have h4 := zmod_finset_of_nnreal_lem_3 S w.aux_sym_545 hn h_step_9506 hrp aux_sym_5944 ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (MeasurableMatrixNs.zmod_finset_lem_3 w P h7 aux_sym_5944 _
    (fun β => MeasurableMatrixNs.of_nnreal_lem_380 ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end aux_sym_10207.AuxNs214

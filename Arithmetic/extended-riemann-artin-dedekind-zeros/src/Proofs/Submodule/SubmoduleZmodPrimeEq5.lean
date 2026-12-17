module

public import Proofs.Matrix.MatrixZmodPrime40
public import Proofs.Finset.FinsetMod37
public import Proofs.Topology.SubgroupZmodPrimeLe2
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureSubgroupFilter6
public import Proofs.Measure.MeasureSubgroupFinsetEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2264

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

theorem eq_of_nnreal_lem_182 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202) (a : ℕ) :
    (auxDef_1091 R h 1 a).up = h • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m)) := by
  have one : aux_sym_2222 (R.X.act.aux_lem_29522 1) (R.X.aux_sym_1545 a).up = (R.X.aux_sym_1545 a).up := aux_sym_6440.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← AuxNs2134.aux_eq_lem_13061, ← one]
  exact aux_sym_6440.ext (funext fun _ => rfl)

theorem eq_of_nnreal_lem_76 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202) (a : ℕ) :
    (auxDef_1091 R h 1 a).aux_sym_9054 = h • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) (hyp (1 : aux_sym_2902 p m) a) := by
  have one : aux_sym_2222 (R.X.act.aux_lem_29522 1) (R.X.aux_sym_1545 a).aux_sym_9054 = (R.X.aux_sym_1545 a).aux_sym_9054 := aux_sym_6440.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (aux_lem_33376 1 a)), ← AuxNs2134.aux_eq_lem_3632, ← one]
  exact aux_sym_6440.ext (funext fun _ => rfl)

theorem of_nnreal_lem_436 [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι a} (S.aux_sym_10683 γ lam ι (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m))) := by
  rw [S.aux_eq_lem_9022 (Submodule.fg_span_singleton _)]
  refine (S.aux_eq_lem_5915 hγ (Submodule.fg_span_singleton _)).2.1.aux_sym_7447 fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show aux_sym_4243 ι v.1 ω = aux_sym_4243 ι v.1 ω'
  rw [← hc, aux_sym_4243, aux_sym_1256.aux_eq_lem_4425]
  exact congrArg (c * ·) (of_finset_lem_47 (Finset.mem_singleton_self _) e)

theorem of_finset_lem_226 {X : Type} [MulAction aux_sym_1256.auxDef_4947 X] {y : X} {n : aux_sym_247} (hy : aux_sym_1256.AuxNs6681 {n} y)
    (σ : Equiv.Perm aux_sym_247) (g : aux_sym_1256.auxDef_4947)
    (hg : ∀ I : Finset aux_sym_247, aux_sym_384.move g.1 (aux_sym_3124 I) = aux_sym_3124 (I.image σ) ∧
      aux_sym_384.move g.1 (aux_sym_90 I) = aux_sym_90 (I.image σ)) :
    aux_sym_1256.AuxNs6681 {σ n} (g • y) := by
  have hB : (aux_sym_1256.aux_sym_788.mk g {n}).aux_sym_7508 (g • y) := by
    show aux_sym_1256.AuxNs6681 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (aux_sym_1256.aux_sym_788.aux_iff_lem_860 (B := ⟨g, {n}⟩) (B' := aux_sym_1256.aux_sym_788.aux_decl_51 {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [aux_sym_1256.aux_sym_788.aux_sym_7508, aux_sym_1256.aux_sym_788.aux_decl_51] using this
  · show aux_sym_384.move g.1 (aux_sym_3124 {n}) = aux_sym_384.move (1 : aux_sym_1256.auxDef_4947).1 (aux_sym_3124 {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show aux_sym_384.move g.1 (aux_sym_90 {n}) = aux_sym_384.move (1 : aux_sym_1256.auxDef_4947).1 (aux_sym_90 {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end AuxNs2264

open AuxNs2264 in
theorem aux_lem_8217 : AuxNs2264 := by
  intro cs aux_sym_5985 aux_sym_4982 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' aux_sym_5944 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1)) := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)
  obtain ⟨I, hI⟩ := (aux_decl_333 m Z).2
  obtain ⟨I', hI'⟩ := (aux_decl_333 m Z').2
  set M := (I ∪ I').sup (fun n : aux_sym_247 => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have aux_sym_3399 : ∀ b, aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : aux_sym_247 => n.2) hb
    simp only [aux_sym_1256.aux_sym_225, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (aux_sym_6703 A) F
  have aux_sym_6302 : Function.Injective t := by
    have low : ∀ x, aux_sym_6703 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((aux_sym_6703 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := aux_sym_6703 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : aux_sym_247 → aux_sym_247 := fun n => (n.1, τ n.2)
  let I₀ : Finset aux_sym_247 := Finset.univ.image fun k => aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [aux_sym_6302 this]
  obtain ⟨σ, S₀, keep, h_step_56003, fix⟩ := AuxNs1985.finset_eq_lem_33 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k)) = aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (t k) := fun k => by
    rw [h_step_56003 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, aux_sym_8187⟩ := finset_eq_lem_144 σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : aux_sym_1256.auxDef_4947 := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, aux_sym_1256.aux_decl_574 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show aux_sym_4243 ι (aux_sym_253 (c k)) (g₀.symm ω) = aux_sym_4243 ι (aux_sym_253 (t k)) ω
    simp only [aux_sym_4243, aux_sym_253, aux_sym_1256.finsupp_eq_lem_8]
    show (((g₀.symm ω (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_step_13590 : ∀ {J : Finset aux_sym_247} {g : aux_sym_1256.auxDef_4947}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, aux_sym_1256.aux_decl_574 g (V b) = V b := fun aux_sym_5952 sub b =>
    aux_sym_1256.Renaming.eq_of_finset_lem_117 aux_sym_5952 (Finset.disjoint_singleton_right.2 fun h => aux_sym_3399 b (sub h))
      (of_finset_lem_47 (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1))), aux_sym_1256.AuxNs2909 (fun ω α => Y α ω) →
      (∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) →
      ∀ k, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (aux_sym_1256.aux_decl_574 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have aux_sym_4795 : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1))), aux_sym_1256.AuxNs2909 (fun ω α => Y α ω) →
      (∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) → aux_sym_1256.AuxNs2909 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (aux_sym_1256.AuxNs1767.aux_lem_1526 ι (1 : aux_sym_2902 p m) c).aux_decl_574 (aux_decl_333 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → aux_sym_1256.aux_sym_1797 → ZMod (p ^ (m + 1))) (hY : aux_sym_1256.AuxNs2909 (fun ω α => Y α ω))
      (hc : ∀ b, aux_sym_1256.aux_decl_574 (aux_decl_333 m Y) (V b) = V b) (b : B),
      matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Y V) (.inr b)
        (auxDef_1091 R (aux_decl_333 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨aux_sym_4982 p W D S U lam m hU hUI ok R (Sum.elim Y V) (aux_decl_333 m Y * π) 1 (.inr b) (aux_sym_4795 Y hY hc) rfl (aux_sym_1759 _)
             (carry Y hY hc),
      tm cs aux_sym_5985 p W D S U lam m hU hUI ok R (Sum.elim Y V) (aux_decl_333 m Y * π) 1 (.inr b) (aux_sym_4795 Y hY hc) rfl (aux_sym_1759 _)
        (carry Y hY hc)⟩
  have hV := h_step_13590 hI Finset.subset_union_left
  have hV' := h_step_13590 hI' Finset.subset_union_right
  refine ⟨V, aux_sym_4795 Z aux_sym_5944 hV, aux_sym_4795 Z' hZ' hV', fun b => ⟨_, level Z aux_sym_5944 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset aux_sym_247} {g : aux_sym_1256.auxDef_4947}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      aux_sym_1256.AuxNs6681 {aux_sym_1256.aux_sym_225 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g aux_sym_5952 sub y hy
    rw [mul_smul]
    refine of_finset_lem_226 hy σ π aux_sym_8187 g J aux_sym_5952 (Finset.disjoint_singleton_left.2 fun h => aux_sym_3399 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := of_nnreal_lem_436 S ok.pf lam ι m (c (.inr b))
  have aux_sym_9054 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine AuxNs5727.ext ?_ ?_
  · rw [eq_of_nnreal_lem_182, eq_of_nnreal_lem_182, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [eq_of_nnreal_lem_76, eq_of_nnreal_lem_76, move hI Finset.subset_union_left aux_sym_9054, move hI' Finset.subset_union_right aux_sym_9054]

end aux_sym_10207.AuxNs2450.AuxNs4129

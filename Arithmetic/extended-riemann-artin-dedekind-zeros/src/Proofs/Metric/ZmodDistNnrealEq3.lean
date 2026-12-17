module

public import Proofs.ZMod.ZmodFinsetCard29
public import Proofs.Measure.MeasureZmodDistLe16
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.ZMod.ZmodPrimeNnreal30
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5084

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_eq_lem_4669 {A : aux_sym_279} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := aux_sym_2792 (0 : ℝ≥0) 1 x
  rwa [aux_sym_10020.zero_smul', one_smul, zero_add, one_smul] at h

theorem dist_sum_le_of_finset_lem_10 {A : aux_sym_279} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)

def aux_decl_56 (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def auxDef_3022 {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.aux_sym_6877 v X π else 0
  | Sum.inr _ => 0

def aux_decl_806 (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem aux_eq_lem_12287 {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (aux_sym_6589 : 0 ≤ v)
    (h_step_508 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    auxDef_6784 e v X α = aux_decl_806 e q α (auxDef_3022 e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [auxDef_6784, aux_decl_806, auxDef_3022, Equiv.symm_apply_apply, ite_true, aux_sym_6449.aux_sym_6877]
      rcases aux_sym_3291 e aux_sym_6589 h_step_508 X π  with h | h <;> simp [h]
    · simp [auxDef_6784, aux_decl_806]
  · simp [auxDef_6784, aux_decl_806]

def auxDef_8849 (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // aux_decl_56 e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (aux_decl_56 e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem card_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (aux_sym_6589 : 0 ≤ v) (h_step_508 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (h_step_38679 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q₀ α) (st α)) :
    Le (fun b X => zmodDef_289 e v b X) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (nnreal_aux 1 (e.aux_sym_6877 v) (aux_sym_256 : AuxStruct302 w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((auxDef_6784 e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X h_step_34477 => ?_⟩
  set B : ∀ α, aux_sym_1797 → ZMod (Q₀ α) := fun α o => A o α with h_step_18648
  set W : ∀ α, aux_sym_1797 → Fin 2 := fun α o => auxDef_3022 e v (X o) α with h_step_33335
  set E : ∀ α, aux_sym_1797 → ZMod (Q₀ α) × ∀ b : {β // aux_decl_56 e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with h_step_41183
  have hR : AuxNs2909 fun o α => E α o := aux_sym_1069.aux_lem_17925 h_step_34477 (auxDef_8849 e Q₀ q)
  obtain ⟨h_step_16104, hRI⟩ := aux_iff_lem_1763.mp hR
  have hBX : ∀ α, AuxNs2909 (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := aux_sym_3104.mp (h_step_16104 α); ⟨h.1, h.2.2⟩
  have h_step_40416 : ∀ α, auxDef_10189 (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : aux_decl_56 e (e.up π) = e (Sum.inl (π, 0)) := by simp [aux_decl_56, aux_sym_6449.up]
        have hl : aux_decl_56 e (e.lo π) = e (Sum.inl (π, 0)) := by simp [aux_decl_56, aux_sym_6449.lo, aux_sym_6449.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [h_step_33335, auxDef_3022, Equiv.symm_apply_apply, ite_true, aux_sym_6449.aux_sym_6877, aux_sym_6449.aux_sym_30, h1, h2]
        rfl
      · simp [h_step_33335, auxDef_3022]
    · simp [h_step_33335, auxDef_3022]
  have h_step_41714 : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (h_step_40416 α)
  have h_step_44610 : ∀ α, Loc (W α) := fun α => (h_step_41714 α).2.1
  have h_step_50880 : AuxNs2970 fun α => aux_sym_352 (B α) (W α) := AuxNs2970.aux_lem_11121 hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := h_step_40416 α ω ω' (congrArg Prod.snd h)
    simp only [aux_sym_352, h1, h2]
  have h_step_39144 : AuxNs2970 W := AuxNs2970.aux_lem_11121 hRI fun α ω ω' h => h_step_40416 α ω ω' (congrArg Prod.snd h)
  have h_step_53770 : ∀ α, AuxNs2909 (B α) := fun α => (hBX α).1
  have aux_sym_2568 : aux_sym_9505 w.A.toAuxStruct53 (fun o => e.aux_sym_6877 v (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o α => W α o) := by
    refine AuxNs4172.aux_eq_lem_2849 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [h_step_33335, auxDef_3022, aux_sym_6449.up] using h3
    · funext α
      simp only [h_step_33335, auxDef_3022]
      rw [h]
  have aux_sym_4641 : aux_sym_9505 w.A.toAuxStruct53 (fun o α => W α o) = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (W α) :=
    (finset_eq_lem_162 w.A h_step_39144 h_step_44610).symm
  have h_step_45126 : ∀ α, (fun o => zmodDef_289 e v (A o) (X o) α) = aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o)) := by
    intro α
    funext o
    simp only [zmodDef_289, aux_sym_76, h_step_18648, h_step_33335, aux_eq_lem_12287 e aux_sym_6589 h_step_508]
  have h_step_11954 : ∀ α, AuxNs2909 (aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o))) := fun α =>
    (Indep.aux_sym_4519 (h_step_53770 α) (h_step_41714 α) fun c => Equiv.addRight ((aux_decl_806 e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).aux_sym_181 = 0 ∧ aux_sym_34 (aux_sym_352 (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toAuxStruct96.mean _ (h_step_53770 α), ((J α).toAuxStruct96.fix _ (h_step_53770 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o)))).aux_sym_181 = 0 ∧
      aux_sym_34 (aux_sym_352 (B α) (W α)) ((J α).Y (aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o)))) := fun α =>
    ⟨(J α).toAuxStruct96.mean _ (h_step_11954 α), ((J α).toAuxStruct96.fix _ (h_step_11954 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [aux_sym_76, h1, h2]⟩
  have hy : ∀ α, (aux_sym_9505 w.A.toAuxStruct53 (W α)).aux_sym_181 = 0 ∧ aux_sym_34 (aux_sym_352 (B α) (W α)) (aux_sym_9505 w.A.toAuxStruct53 (W α)) :=
    fun α => ⟨aux_eq_zero_lem_1234 _ (h_step_44610 α), (aux_sym_9660 (h_step_44610 α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have aux_sym_6612 := (aux_sym_2044 h_step_50880 hx0 hy).1
  have r1 := (aux_sym_2044 h_step_50880 hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := log_card_le_lem_38 (h_step_44610 α)
    norm_num at h1
    linarith [sc.aux_sym_5686, sc.aux_sym_10381, Real.log_two_lt_d9]
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.aux_sym_5686 10)
  have h_step_13602 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) aux_sym_2708
    simpa [one_div] using h1
  have hκ : ∀ α c, |(aux_decl_806 e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [h_step_38679 α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [aux_decl_806] <;> linarith
      · simpa [aux_decl_806, hi] using h0
    · simpa [aux_decl_806] using h0
  have hgoal : dist (aux_sym_4518 Finset.univ (fun α => (J α).Y (B α)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o α => W α o))
      (aux_sym_4518 Finset.univ (fun α => (J α).Y (aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o)))) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [aux_sym_4641, aux_sym_6612, r1]
    refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w (J α) (h_step_53770 α) (h_step_44610 α) (h_step_41714 α) (hH α) (aux_decl_806 e q α) h_step_13602 (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_55675 : (fun α => (J α).toAuxStruct96.Y (fun o => zmodDef_289 e v (A o) (X o) α)) =
      fun α => (J α).Y (aux_sym_76 (B α) (fun o => aux_decl_806 e q α (W α o))) := funext fun α => by rw [h_step_45126 α]
  change dist (aux_sym_4518 Finset.univ (fun α => (J α).toAuxStruct96.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o)))
      (aux_sym_4518 Finset.univ (fun α => (J α).toAuxStruct96.Y (fun o => zmodDef_289 e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o))) ≤ _
  rw [one_smul, aux_eq_lem_4669, aux_sym_2568, h_step_55675]
  exact hgoal

end aux_sym_10207.aux_sym_5838.AuxNs5084

module
public import Proofs.Metric.ZmodDistExpEq3
public import Proofs.Measure.MeasureZmodFinset2
public import Proofs.Metric.DistNnreal6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_sym_4539 {A : aux_sym_279} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).aux_sym_181 = 0) :
    (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).aux_sym_181 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).aux_sym_181 = 0
      rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : A.M.F), aux_sym_6440.aux_sym_1080]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_sym_6440.aux_eq_lem_2289, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace AuxNs1641
variable (L : AuxNs1641)

theorem finset_lem_11 (w : AuxNs1686) {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} (t : AuxStruct14 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, aux_sym_1797 → ZMod (L.aux_sym_10933 k)) (aux_sym_5944 : ∀ k < L.n, AuxNs2909 (Z k)) (V : Fin L.n → aux_sym_1797 → ℤ)
    (hV : ∀ k : Fin L.n, V k = aux_sym_1850 (Z k)) :
    w.AuxNs6522 sc (fun α : Fin L.n => (t.trunc (L.n - α)).aux_sym_3831) V
      (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((aux_sym_6957 (L.n - 0) 0).names (Z 0) (aux_sym_5944 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).aux_sym_3831
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => aux_sym_6957 (L.n - (e k : ℕ)) k
  have aux_sym_2202 : (aux_sym_4518 (Finset.range L.n) fun k => (J k).Y (Z k)) =
      aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (Z k) := by
    refine aux_eq_lem_11186 _ fun k hk => ?_
    show (aux_sym_6957 (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, AuxNs5949 sc.n (a α) := fun α => t.aux_lem_10630 ((Nat.sub_le _ _).trans hF.aux_sym_9024)
  have hZ' : ∀ k ∈ Finset.range L.n, AuxNs2909 (Z k) := fun k hk => aux_sym_5944 k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = aux_sym_1850 (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.fld_2645]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.fld_440]
  have key := w.of_exp_log_lem_4 (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.fld_2091 h1 h2 hF.fld_5 hF.log_fld_12 h3 h4
  rw [aux_sym_2202] at key
  exact key

theorem dist_finset_le_lem_11 (w : AuxNs1686) {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} (t : AuxStruct14 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : auxDef_4947)
    (hγ : ∀ k < L.n, aux_decl_574 γ (L.X k) = aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω)
    (h_step_41139 : ∀ k < L.n, aux_sym_297 (fun ω => aux_sym_1850 (aux_decl_574 γ₀ (aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω)) ω ≠
      L.small (aux_sym_1850 L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_decl_574 γ₀ (aux_decl_574 γ (L.X k))))
      (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 1) k))) ≤ 20 * sc.e := by
  classical
  have h_step_19147 : L.aux_sym_6888 1 = aux_sym_1850 L.R := by
    funext ω
    simp [aux_sym_6888]
  have aux_sym_10342 := L.finset_lem_11 w t hF hnpos aux_sym_6957 (fun k => aux_decl_574 γ₀ (aux_decl_574 γ (L.X k)))
    (fun k hk => ((L.aux_lem_17867 hk).aux_decl_574 γ).aux_decl_574 γ₀) (fun α => aux_sym_1850 (aux_decl_574 γ₀ (aux_decl_574 γ (L.X α)))) (fun α => rfl)
  have aux_sym_7983 := L.finset_lem_11 w t hF hnpos aux_sym_6957 (fun k => aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 1) k))
    (fun k hk => L.aux_lem_4717 (Or.inr rfl) hk) (fun α => L.small (L.aux_sym_6888 1) α)
    (fun α => (L.aux_eq_lem_9434 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have h_step_4407 : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.fld_1346
  refine AuxNs1686.AuxNs6522.aux_le_lem_87 w aux_sym_10342 aux_sym_7983 (fun α => ?_) (fun P hP => ?_)
  · have h := h_step_41139 α α.2
    rw [← hγ α α.2, ← h_step_19147] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, h_step_5659, h_step_24605⟩ := L.aux_le_lem_1849 (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : AuxNs2909 (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := h_step_5659.comp (aux_lem_30302 res hres)
    refine ⟨fun α => aux_decl_574 γ₀ (aux_decl_574 γ fun ω => E₀ ω (Fin.castSucc α)), (hU.aux_decl_574 γ).aux_decl_574 γ₀, fun α => ?_⟩
    let A : aux_sym_1797 → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ aux_sym_4713 _ (aux_sym_1850 (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp h_step_5659.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (L.X α))) :=
        Loc.comp (L.aux_lem_17867 α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.aux_sym_352 h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : aux_sym_297 (fun ω => aux_decl_574 γ₀ (aux_decl_574 γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        aux_sym_4713 _ (aux_sym_1850 (aux_decl_574 γ₀ (aux_decl_574 γ (L.X α)))) ω) = aux_sym_297 A := by
      show aux_sym_297 (aux_decl_574 γ₀ (aux_decl_574 γ A)) = aux_sym_297 A
      rw [aux_eq_lem_7317 γ₀ (hA.aux_decl_574 γ), aux_eq_lem_7317 γ hA]
    rw [hpr]
    have hmono : aux_sym_297 A ≤ aux_sym_297 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (L.auxDef_4538 L.n j) ω) := by
      unfold aux_sym_297
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.auxDef_4538 L.n (Fin.castSucc α) = aux_sym_1850 (L.X α) := by
        simp only [auxDef_4538, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (h_step_24605.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [AuxNs1641.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.fld_2715; omega)
    have h_step_27044 : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) h_step_27044 hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have aux_sym_9222 : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.aux_sym_1041 P hP
    have := sc.aux_sym_3445
    linarith

end AuxNs1641
end aux_sym_9833

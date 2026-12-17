module

public import Proofs.Measure.MeasureLinearMapZmodEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_2444
variable {p : ℕ} [Fact p.Prime]

structure AuxNs413 (W : zmodPrimeDef_17 p) where
  aux_sym_2265 : (ℝ → ℝ≥0) → (aux_sym_1797 → ZMod p) → W.M.F
  eqv : ∀ γ, aux_sym_5666 p γ → Eqv (aux_sym_2265 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → AuxNs857 p W.M
  aux_sym_5494 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, aux_sym_5666 p γ → d ≠ 0 → (B ι).F γ d = aux_sym_2265 γ (aux_sym_198 p ι d)
  one : ∀ e, AuxNs2909 e → aux_sym_2265 1 e = aux_sym_9505 W e
  finsupp_fld : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = aux_sym_9505 W (zmodDef_244 ι i φ) ⊞₂ finsetDef_215 W (finsetDef_233 p ι i)

private theorem aux_eq_lem_1423 {Γ : Type} [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    ∃ g : auxDef_4947, aux_decl_574 g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem aux_ne_zero_lem_626 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : zmodPrimeDef_17 p}
theorem aux_lem_16472 [W.IsDense] : Nonempty (AuxNs413 W) := ⟨{
  aux_sym_2265 γ := auxDef_13770 (aux_sym_198 p (.refl ℕ) (e p 0)) ((aux_sym_8417 W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (aux_eq_lem_10563 (aux_lem_22160 (aux_ne_zero_lem_626 0)) (aux_lem_24014 hγ (aux_ne_zero_lem_626 0))).1
  m := (aux_sym_8417 W (.refl ℕ)).m
  B := aux_sym_8417 W
  aux_sym_5494 ι := aux_eq_lem_6653 W ι _
  link ι _ _ hγ hd := aux_eq_lem_4180 hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := aux_eq_lem_1423 (aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_626 0)) hE
    rw [aux_eq_lem_8032 (aux_lem_24014 aux_lem_24873 (aux_ne_zero_lem_626 0)), aux_eq_lem_14770 (aux_ne_zero_lem_626 0), aux_sym_7913 g (aux_lem_4491 _)]
  finsupp_fld _ _ _ h h₀ := eq_of_finset_lem_266 h₀ (finset_finsupp_iff_lem.2 h) }⟩

namespace AuxNs413
variable [W.IsDense] (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {e e' : aux_sym_1797 → ZMod p}

section AuxNs6103
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem aux_eq_lem_10409 (ι : ℕ ↪ ℕ) (g : auxDef_4947) (hγ : aux_sym_5666 p γ) {d : auxDef_270 p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.aux_sym_2265 γ (aux_decl_574 g (aux_sym_198 p ι d)) := by
  rw [AuxNs857.aux_eq_lem_14042, D.link ι γ d hγ hd, D.eqv γ hγ g _ (aux_lem_22160 hd)]
omit [W.IsDense] in
private theorem aux_lem_52 (he : AuxNs2909 e) : ∃ B : AuxNs857 p W.M, B.m = D.m ∧ ∀ {γ}, aux_sym_5666 p γ →
    D.aux_sym_2265 γ e = B.F γ (aux_sym_4249.aux_sym_1256.e p 0) := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1423 (aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_626 0)) he
  exact ⟨(D.B _).move g, D.aux_sym_5494 _, fun hγ => (D.aux_eq_lem_10409 _ g hγ (aux_ne_zero_lem_626 0)).symm⟩
omit [W.IsDense] in
private theorem aux_lem_632 {φ : AuxNs781 p} (h₀ : φ ≠ 0) {n : ℕ} (hn : AuxNs381 (Finset.range n) φ) :
    (D.B ι).H 1 φ = finsetDef_401 W ι (Finset.range n) φ := D.finsupp_fld ι φ n (finset_finsupp_iff_lem.1 hn) h₀

private theorem of_finset_lem_142 {I : Finset aux_sym_247} (hI : ∀ l, aux_sym_225 p (ι l) ∉ I) {y : W.M.F} (hy : AuxNs6681 I y) :
    (D.B ι).AuxNs3975 y := by
  refine (D.B ι).aux_lem_3759 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d aux_lem_24873 hd, D.one _ (aux_lem_22160 hd), aux_sym_876, eq_zero_of_finset_lem_24 (of_finset_lem_251 fun l _ => hI l)
      (aux_lem_13361 (aux_lem_4491 d)) (of_finset_lem_204 subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (eventually_filter_lem hφ).exists
    rw [D.aux_lem_632 hφ.1 hn, aux_sym_876,
      eq_zero_of_finset_lem_24 (of_finset_lem_251 fun l _ => hI l) (of_finset_lem_177 _ φ) (of_finset_lem_371 _ φ) hy]
private theorem aux_lem_5969 (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : aux_sym_6945 y) : (D.B ι).AuxNs3975 y :=
  D.of_finset_lem_142 (I := ∅) (by simp) fun g _ _ _ => hy g

private def aux_sym_317 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] auxDef_270 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end AuxNs6103

private theorem aux_mem_lem_1392 : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.aux_sym_5494 (.refl ℕ)]
  exact (D.B _).aux_eq_zero_lem_292

include hγ
theorem aux_sym_2841 : AuxStruct273 (D.aux_sym_2265 γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1423 (aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_626 0)) hE
  rw [← D.aux_eq_lem_10409 _ g hγ (aux_ne_zero_lem_626 0), AuxNs857.aux_eq_lem_14042]
  refine AuxNs3846.g (fun y hy => ?_) g
  rw [aux_sym_876, ((D.aux_lem_5969 _ hy).aux_sym_8338 hγ).1 _ (aux_ne_zero_lem_626 0)]⟩
theorem aux_sym_303 (he : AuxNs2909 e) {c : ZMod p} (hc : c ≠ 0) : D.aux_sym_2265 γ (fun ω => c * e ω) = D.aux_sym_2265 γ e := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1423 (aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_626 0)) he
  rw [← D.aux_eq_lem_10409 _ g hγ (aux_ne_zero_lem_626 0), ← AuxNs857.eq_of_zmod_lem_299 _ hγ hc, D.aux_eq_lem_10409 _ g hγ (smul_ne_zero hc (aux_ne_zero_lem_626 0)), aux_eq_lem_4425]
  rfl
theorem smul (he : AuxNs2909 e) (c : ℝ≥0) : D.aux_sym_2265 (c • γ) e = c • D.aux_sym_2265 γ e := by
  obtain ⟨B, -, hB⟩ := D.aux_lem_52 he
  rw [hB hγ, hB (hγ.smul c), B.aux_sym_3689 hγ c (aux_ne_zero_lem_626 0)]
section Two
include hγ'
theorem add (he : AuxNs2909 e) : D.aux_sym_2265 (γ + γ') e = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ' e := by
  obtain ⟨B, -, hB⟩ := D.aux_lem_52 he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.aux_sym_8892 hγ hγ' (aux_ne_zero_lem_626 0)]
theorem aux_sym_4277 (he : AuxNs2909 e) : aux_sym_6129 (D.aux_sym_2265 γ e) (D.aux_sym_2265 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.aux_lem_52 he
  rw [hB hγ, hB hγ', B.aux_eq_lem_7142 hγ hγ' (aux_ne_zero_lem_626 0), hm]
theorem congr (he : AuxNs2909 e) (h : γ =ᵐ[D.m] γ') : D.aux_sym_2265 γ e = D.aux_sym_2265 γ' e := by
  obtain ⟨B, hm, hB⟩ := D.aux_lem_52 he
  rw [hB hγ, hB hγ', B.aux_eq_lem_8159 hγ hγ' (hm ▸ h) (aux_ne_zero_lem_626 0)]
omit hγ' in
private theorem aux_lem_22474 : Le (D.aux_sym_2265 γ) (D.aux_sym_2265 γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := aux_eq_lem_1423 (aux_lem_10183 (ι := .refl ℕ) lin_indep_zmod_lem_2) hE
  obtain ⟨rfl, rfl⟩ : aux_decl_574 g (aux_sym_198 p (.refl ℕ) (aux_sym_4249.aux_sym_1256.e p 0)) = E ∧ aux_decl_574 g (aux_sym_198 p (.refl ℕ) (aux_sym_4249.aux_sym_1256.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : aux_sym_4249.aux_sym_1256.e p 0 + aux_sym_4249.aux_sym_1256.e p 1 ≠ 0 := fun h => by simpa [aux_sym_4249.aux_sym_1256.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).aux_sym_4246 hγ lin_indep_zmod_lem_2
  rwa [D.aux_eq_lem_10409 _ g hγ (aux_ne_zero_lem_626 0), D.aux_eq_lem_10409 _ g hγ (aux_ne_zero_lem_626 1), D.aux_eq_lem_10409 _ g hγ ne, aux_lem_32335] at this
private theorem aux_eq_lem_59 (he : AuxNs2909 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 (γ' - γ) e = D.aux_sym_2265 γ' e := by
  rw [← D.add hγ (hγ'.aux_sym_60 hγ.1) he]
  exact D.congr (hγ.add (hγ'.aux_sym_60 hγ.1)) hγ' he (D.aux_mem_lem_1392.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.aux_sym_2265 γ) (D.aux_sym_2265 γ') := by
  refine aux_sym_85.2 (aux_iff_lem_910.2 fun E' h_step_42058 => ?_)
  rw [← D.aux_eq_lem_59 hγ hγ' h_step_42058 h]
  exact AuxNs1023.box (D.aux_sym_2841 hγ) ((D.eqv γ hγ).aux_sym_35 h_step_42058) ((D.eqv _ (hγ'.aux_sym_60 hγ.1)).aux_sym_35 h_step_42058)
    (aux_iff_lem_910.1 (aux_sym_85.1 (D.aux_lem_22474 hγ)) E' h_step_42058)
end Two
theorem aux_sym_127 (he : AuxNs2909 e) : aux_sym_6129 (aux_sym_9505 W e) (D.aux_sym_2265 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.aux_sym_4277 aux_lem_24873 hγ he
omit hγ in
private theorem eq_of_nnreal_lem_20 (he : AuxNs2909 e) (ϱ : ℝ≥0) : D.aux_sym_2265 (fun _ => ϱ) e = ϱ • aux_sym_9505 W e := by
  rw [← D.one e he, ← D.smul aux_lem_24873 he]
  exact congrArg (D.aux_sym_2265 · e) (funext fun _ => (mul_one ϱ).symm)
theorem aux_sym_10656 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.aux_sym_2265 γ) fun e => ϱ • aux_sym_9505 W e := fun E E' hE => by
  beta_reduce
  rw [← D.eq_of_nnreal_lem_20 (aux_sym_3104.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem aux_sym_256 (he : AuxNs2909 e) : D.aux_sym_2265 0 e = 0 := (D.eq_of_nnreal_lem_20 he 0).trans (aux_sym_10020.nnreal_eq_zero_lem_2 _)
theorem log_eq_zero_lem_7 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_626 (p := p) 0)
  have mass := D.aux_sym_127 aux_lem_24873 he
  rw [D.one _ he, aux_sym_2604, aux_eq_lem_12804 he.1, he.H, ZMod.card] at mass
  exact ⟨D.aux_sym_5494 (.refl ℕ) ▸ inferInstance, D.aux_mem_lem_1392, by simpa using mass.symm⟩

private theorem aux_sym_670 {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • aux_sym_4518 s u = aux_sym_4518 s fun α => c • u α := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons a l ih => exact (aux_sym_7451 c (u a) _).trans (congrArg _ ih)
private theorem aux_eq_zero_lem_1626 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : aux_sym_4518 s u = 0 := by
  rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (aux_sym_4518 s u), aux_sym_670, aux_sym_4518, aux_sym_4518]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), aux_sym_10020.eq_zero_of_nnreal_lem])
private theorem aux_eq_lem_3505 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    aux_sym_4518 Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), eq_of_finset_lem_289 (nnreal_eq_lem_69 (u α) 0) (Finset.notMem_erase α _),
    aux_eq_zero_lem_1626 fun β hβ => h β (Finset.ne_of_mem_erase hβ), aux_sym_4274]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem aux_eq_lem_14483 (he : AuxNs2909 e) : AuxNs5943 {x | ∃ γ, aux_sym_5666 p γ ∧ x = D.aux_sym_2265 γ e} where
  zero := ⟨0, .const 0, (D.aux_sym_256 he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem aux_eq_lem_6757 (he : AuxNs2909 e) {γ₀ γ γ'} (h_step_41139 : aux_sym_5666 p γ₀) (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    aux_sym_6129 (D.aux_sym_2265 γ₀ e) (D.aux_sym_2265 (γ + γ') e) = aux_sym_6129 (D.aux_sym_2265 γ₀ e) (D.aux_sym_2265 γ e) + aux_sym_6129 (D.aux_sym_2265 γ₀ e) (D.aux_sym_2265 γ' e) := by
  obtain ⟨B, -, hB⟩ := D.aux_lem_52 he
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux_lem_3432 (fun _ : Unit => aux_sym_4249.aux_sym_1256.e p 0) (fun _ => finsuppDef_53 p 0)
    (fun _ => (aux_lem_30007 0).of_finset_lem_238 fun h => by simpa [finsuppDef_53] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [aux_sym_4249.aux_sym_1256.e, finsuppDef_53]
  rw [D.add hγ hγ' he, hB h_step_41139, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () h_step_41139).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ γ α, aux_sym_5666 p γ → D.aux_sym_2265 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, aux_sym_5666 p (γ α)) ∧ x = aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α) := by
  obtain ⟨aux_sym_4795, indep⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨Z, -, aux_sym_5944⟩ := aux_lem_9289 Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, aux_sym_5666 p (γ α)) (hγ' : ∀ α, aux_sym_5666 p (γ' α)) =>
    dist_finset_eq_lem_9 indep aux_sym_5944.symm (fun α => D.aux_eq_lem_14483 (aux_sym_4795 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.aux_sym_2841 hγ).aux_sym_3123 _ (aux_sym_4795 α), (D.eqv γ hγ).aux_sym_35 (aux_sym_4795 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (aux_lem_5172 Z).1.zero (aux_lem_5172 Z).1.zero
  simp only [aux_sym_4274, aux_eq_zero_lem_1076, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, aux_sym_5666 p (γ α)) → (∀ α, aux_sym_5666 p (γ' α)) →
      (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)) ⊞₂ (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ' α) (E α)) =
        aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (aux_sym_4795 _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (aux_eq_zero_lem_1626 fun α _ => D.aux_sym_256 (aux_sym_4795 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [aux_sym_670, D.smul (hγ _) (aux_sym_4795 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, h_step_41139, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ h_step_41139 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ h_step_41139 hγ).2.2.1,
      (prod γ₀ γ' h_step_41139 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.aux_eq_lem_6757 (aux_sym_4795 α) (h_step_41139 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [aux_eq_lem_3505 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.aux_sym_256 (aux_sym_4795 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (aux_lem_5172 _).1.aux_sym_4518 fun α _ =>
      ((D.eqv _ (hγ α)).aux_sym_35 (aux_sym_4795 α)).mono fun _ _ h => congrFun h α⟩

private theorem aux_sym_7207 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ} (hγ : aux_sym_5666 p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have aux_sym_5108 := (aux_sym_5666.const (p := p) ϱ).aux_sym_60 hγ.1
  have sum := hγ.add aux_sym_5108
  have all := (aux_lem_24873 (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.aux_eq_zero_lem_292).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_5502 all all hφ, B.aux_eq_lem_5502 sum sum hφ, B.aux_eq_lem_5502 all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux_lem_3432 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have aux_sym_2786 : B.F _ d ⊞₂ B.H _ φ = 0 := B.aux_sym_2786 aux_sym_5108 hφ (hd ▸ one_ne_zero)
  rw [← B.aux_sym_6056 aux_lem_24873 ϱ hφ, congr, B.aux_lem_2651 hγ aux_sym_5108 hφ,
    flat.aux_lem_58 (mem _ () hγ).2 (mem _ () aux_sym_5108).2 (mem _ () aux_sym_5108).1, aux_sym_7494 (B.H _ φ) (B.F _ d), aux_sym_2786,
    aux_sym_4274]

omit [W.IsDense] in
private theorem aux_lem_11435 {n : ℕ} {φ : AuxNs781 p} (hn : AuxNs381 (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, aux_sym_5910 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => aux_lem_399 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem zmod_finsupp_eq_zero_of_finset_lem_2 {n : ℕ} {E : Fin n → aux_sym_1797 → ZMod p} (φ : AuxNs781 p)
    {Z : aux_sym_1797 → hyp (Finset.range n) φ → ZMod p} (aux_sym_5944 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : aux_sym_9505 W Z =
      aux_sym_9505 W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, aux_sym_5910 p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine aux_eq_lem_12077 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [aux_sym_5944, aux_sym_5944]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, aux_sym_317 Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [aux_sym_317, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_step_5840 : aux_sym_5910 p n (aux_sym_317 Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [aux_sym_317, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [aux_sym_5944, val] using congrFun h ⟨_, h_step_5840, by simpa only [apply _ h_step_5840, val] using a.2⟩

theorem zmod_finsupp_ne_zero_lem {n : ℕ} {B : aux_sym_788} {E : Fin n → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : AuxNs857 p W.M, B'.m = D.m ∧
      (∀ γ (d : auxDef_270 p), aux_sym_5666 p γ → d ≠ 0 → aux_sym_5910 p n d → B'.F γ d = D.aux_sym_2265 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : AuxNs781 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        aux_sym_9505 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.aux_sym_191 W) ∧
      ∀ γ (φ : AuxNs781 p), aux_sym_5666 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        AuxNs3846 (B'.H γ φ) ∧ B.aux_sym_7508 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := aux_lem_12999 (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : auxDef_270 p), aux_sym_5666 p γ → d ≠ 0 → aux_sym_5910 p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.aux_sym_2265 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.aux_eq_lem_10409 _ g hγ hd, hg d hn]
  have hH : ∀ φ : AuxNs781 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      aux_sym_9505 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.aux_sym_191 W := fun φ hn h₀ => by
    rw [AuxNs857.aux_eq_lem_5096, D.aux_lem_632 h₀ (finset_finsupp_iff_lem.2 hn), eq_of_finset_lem_301, neg]
    exact congrArg (· ⊞₂ _) (zmod_finsupp_eq_zero_of_finset_lem_2 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.aux_sym_5494 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [AuxNs857.aux_eq_lem_5096]
    refine AuxNs3846.g (fun y hy => ?_) g
    rw [aux_sym_876, ((D.aux_lem_5969 _ hy).aux_sym_8338 hγ).2.1 φ ((finset_finsupp_iff_lem.2 hn).of_finset_lem_238 h₀)]
  · obtain ⟨ϱ, h_step_2350⟩ := hγ.2
    obtain ⟨d, h_step_5840, hd⟩ := aux_lem_11435 (finset_finsupp_iff_lem.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have aux_sym_5108 := (aux_sym_5666.const (p := p) ϱ).aux_sym_60 hγ.1
    have on : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, auxDef_10189 Z (fun ω α => E α ω) → B.auxDef_12924 Z := fun h =>
      hB.ge.trans (aux_le_lem_491 h)
    have sum : ∀ {ω ω' : aux_sym_1797} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [aux_sym_7207 _ hγ (fun μ hμ => h_step_2350 ⟨μ, hμ, rfl⟩) ((finset_finsupp_iff_lem.2 hn).of_finset_lem_238 h₀) hd, hH φ hn h₀, hF _ d aux_sym_5108 d₀ h_step_5840]
    refine (aux_sym_6925 B).1.box _ ((aux_sym_6925 B).1.smul ϱ _ ((aux_sym_6925 B).1.box _ ?_ _ B.aux_lem_7423.2)) _ ?_
    · exact (aux_sym_9660 (hE.1.aux_decl_1006 fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ aux_sym_5108).aux_sym_35 (hg d h_step_5840 ▸ (aux_lem_22160 d₀).aux_decl_574 g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem eq_of_zmod_lem_282 (ι : ℕ ↪ ℕ) (d d' : auxDef_270 p) (v : OnePoint (ZMod p)) :
    aux_sym_198 p ι (zmodDef_303 p d d' v) = aux_sym_4010 (aux_sym_198 p ι d) (aux_sym_198 p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [zmodDef_303, aux_sym_4010, aux_lem_32335, aux_eq_lem_4425, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem ne_zero_of_zmod_lem_10 (v : OnePoint (ZMod p)) : zmodDef_303 p (aux_sym_4249.aux_sym_1256.e p 0) (aux_sym_4249.aux_sym_1256.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact aux_ne_zero_lem_626 1
  | coe s => exact fun h => by simpa [zmodDef_303, aux_sym_4249.aux_sym_1256.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem aux_lem_3397 {Γ Δ : Type} [Fintype Γ] {E E' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E')
    (h : Indep E Z) (h' : Indep E' Z) : AuxNs2429 (aux_sym_352 E Z) (aux_sym_352 E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, h_step_42058.2]

theorem of_zmod_finset_lem_4 {Δ : Type} {Z : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) (aux_sym_5944 : Indep (aux_sym_352 e e') Z) {γ} (hγ : aux_sym_5666 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s) :
    aux_sym_312 p N (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v) ⊞₂ y v) s =
      aux_sym_312 p N (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s ⊞₂ aux_sym_312 p N y s := by
  obtain ⟨I, hI⟩ := aux_sym_5944.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_lem_23 (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have aux_sym_3399 : ∀ l, aux_sym_225 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have aux_sym_4795 := aux_lem_10183 (ι := ι) (lin_indep_zmod_lem_2 (p := p))
  have dep : DependsOn (aux_sym_352 (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 0)) (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 1))) (aux_decl_51 p ι {0, 1} : Set aux_sym_247) :=
    fun _ _ h => Prod.ext (of_finset_lem_188 (Finsupp.support_single_subset.trans (by simp)) h)
      (of_finset_lem_188 (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (aux_sym_4795.1.aux_sym_352 ⟨I, hI⟩) (he.1.aux_sym_352 ⟨I, hI⟩)
    (aux_lem_3397 aux_sym_4795 he (of_finset_lem_76 dep hI (of_finset_lem_251 fun l _ => aux_sym_3399 l)) aux_sym_5944)
  obtain ⟨rfl, rfl, fix⟩ : aux_decl_574 g (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 0)) = e ∧ aux_decl_574 g (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 1)) = e' ∧ aux_decl_574 g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (zmodDef_303 p (aux_sym_4249.aux_sym_1256.e p 0) (aux_sym_4249.aux_sym_1256.e p 1) v) =
      D.aux_sym_2265 γ (aux_sym_4010 (aux_decl_574 g (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 0))) (aux_decl_574 g (aux_sym_198 p ι (aux_sym_4249.aux_sym_1256.e p 1))) v) := fun v => by
    rw [← AuxNs857.aux_eq_lem_14042, D.aux_eq_lem_10409 ι g hγ (ne_zero_of_zmod_lem_10 v), eq_of_zmod_lem_282]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).of_zmod_finset_lem_4 lin_indep_zmod_lem_2 hγ N y (fun v aux_sym_6589 => D.of_finset_lem_142 aux_sym_3399 ((hy v aux_sym_6589).aux_sym_7447 hI)) s).1
  simp only [aux_sym_5795, eq_of_zmod_lem_330, line] at this
  rwa [aux_eq_lem_16612 N (fun v aux_sym_6589 => hy v aux_sym_6589 g fix), aux_eq_lem_16612 N fun v aux_sym_6589 => congrArg (_ ⊞₂ ·) (hy v aux_sym_6589 g fix)] at this
end AuxNs413

end aux_sym_4249.aux_sym_1256

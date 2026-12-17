module

public import Proofs.Measure.MeasureIntegralZmodEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

theorem AuxNs2909.of_zmod_lem_277 {n : ℕ} {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 fun ω (a : Fin 2 × Fin n) => (aux_sym_1611 p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => aux_sym_1611 p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (zmod_bijective_lem_5 n).comp_left
  exact h.aux_sym_2781.comp (aux_lem_18682 (Equiv.ofBijective _ bij))
theorem AuxNs3348.aux_eq_lem_3432 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : aux_sym_1797 → R) :
    aux_sym_378 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [aux_sym_378]

namespace AuxNs5555
open AuxNs1518 AuxNs3348
variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
include h hG
private theorem Lift.aux_sym_3472 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (g : aux_sym_2902 p j) :
    AuxNs1563 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_25787 : ℝ)) (q (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 g 1))) ∧
    O.aux_sym_8744 (q (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 g 1))) =
      O.aux_sym_8744 (ϱ • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ h_step_25787 • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g 1))) ⊞₂
        (O.Z.F γ (zmodDef_53 (aux_sym_53 g 0)) ⊞₂ O.Z.F γ' (zmodDef_53 (aux_sym_53 g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)) ∈ auxDef_14229 G g := fun c i => ((nnreal_finsupp_lem h hG g i).smul h hG c).aux_sym_208
  refine ⟨(hq.aux_sym_4902 h hG g 0).box h hG (hq'.aux_sym_4902 h hG g 1), ?_⟩
  rw [O.aux_eq_lem_8526 h hG (hq.aux_sym_4902 h hG g 0).aux_sym_208 (hq'.aux_sym_4902 h hG g 1).aux_sym_208, hq.aux_eq_lem_10386 h hG (aux_ne_zero_lem_581 g 0),
    hq'.aux_eq_lem_10386 h hG (aux_ne_zero_lem_581 g 1), O.aux_eq_lem_8526 h hG (mem ϱ 0) (mem h_step_25787 1), O.eq_of_nnreal_lem_456, O.eq_of_nnreal_lem_456,
    O.of_nnreal_lem_205 h hG (O.aux_lem_24441 h hG g hq.aux_sym_8338 (aux_ne_zero_lem_581 g 0)) (O.aux_lem_24441 h hG g hq'.aux_sym_8338 (aux_ne_zero_lem_581 g 1))]
private theorem Lift.aux_sym_4519 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (h_step_2350 : ϱ ≤ h_step_25787) (m : ℕ)
    (aux_sym_8417 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := aux_lem_18254 (1 : aux_sym_2902 p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.aux_lem_2523 hL
  rw [← hq.aux_sym_2841.eqv σ _ h₀.aux_decl_90, ← hq'.aux_sym_2841.eqv σ _ h₀.snd, ← aux_sym_5795]
  refine (congrArg (· ⊞₂ _) (hq.aux_sym_2841.eqv σ _ (h₀.aux_lem_5600 (m • ·)).aux_decl_90).symm).trans
    ((aux_sym_5795 _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have aux_sym_2528 : zmodDef_53 (aux_sym_253 0 + (m : ZMod (p ^ (j + 1))) • aux_sym_253 1 : aux_sym_7019 p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, finsupp_eq_lem_118, eq_of_zmod_lem_220, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := eq_of_lin_indep_zmod_lem_9 (a := aux_sym_253 0 + (m : ZMod (p ^ (j + 1))) • aux_sym_253 1) (b := (aux_sym_253 1 : aux_sym_7019 p j))
    (by rw [aux_sym_2528, finsupp_eq_lem_118]; exact lin_indep_zmod_lem_12 _)
  have h_step_2063 : aux_sym_9634 (aux_sym_53 g 0) = fun ω => aux_sym_9634 (aux_sym_53 1 0) ω + m • aux_sym_9634 (aux_sym_53 1 1) ω := by
    simp only [g₀, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425, nsmul_eq_mul]
    rfl
  have h_step_25716 : aux_sym_9634 (aux_sym_53 g 1) = aux_sym_9634 (aux_sym_53 1 1) := congrArg aux_sym_9634 g₁
  have flat : ∀ {x : aux_sym_6687 W (j + 1)}, Eqv x → Le x x →
      ϱ • x (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ h_step_25787 • x (aux_sym_9634 (aux_sym_53 g 1)) = ϱ • x (aux_sym_9634 (aux_sym_53 1 0)) ⊞₂ h_step_25787 • x (aux_sym_9634 (aux_sym_53 1 1)) := fun hx le => by
    rw [h_step_2063, h_step_25716]
    exact (le.aux_lem_75 h_step_2350).aux_lem_143 (hx.smul ϱ) (hx.smul h_step_25787) m h₀
  obtain ⟨aux_sym_4902, aux_sym_8744⟩ := hq.aux_sym_3472 h hG hq' g
  obtain ⟨h_step_27766, h_step_27094⟩ := hq.aux_sym_3472 h hG hq' 1
  have up := hG.zmod_lt_lem_8 h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, aux_sym_2528, finsupp_eq_lem_118, aux_sym_8417, ← finsupp_eq_lem_118 (j := j), ← finsupp_eq_lem_118 (j := j), ← g₀] at aux_sym_8744
  rw [← h_step_2063]
  rw [g₁] at aux_sym_4902
  exact O.aux_eq_lem_3793 h hG (aux_sym_4902.congr h hG (by rw [finsupp_of_nnreal_lem_2, finsupp_of_nnreal_lem_2, flat aux_lem_13833 aux_lem_10197])).aux_sym_208 h_step_27766.aux_sym_208
    (aux_sym_8744.trans h_step_27094.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (h_step_2350 : ϱ ≤ h_step_25787)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.aux_sym_4519 h hG hq' h_step_2350 1 (by simpa using O.Z.aux_lem_8200 hq.aux_sym_8338 hq'.aux_sym_8338 hγ) hE
theorem of_nnreal_lem_43 (O : AuxNs5555 D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.aux_lem_27726 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_step_2350 : ϱ ≤ h_step_25787) {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_step_25787 • G.up (j + 1) L' = q L ⊞₂ h_step_25787 • G.up (j + 1) L' := by
  simpa using hq.aux_sym_4519 h hG (O.of_nnreal_lem_43 h hG h_step_25787) h_step_2350 p (by simp) hL
private theorem Lift.eq_of_matrix_zmod_lem_40 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : aux_sym_1611 p 0 (g 0 1) = 0) :
    q (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (aux_sym_378 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.of_nnreal_lem_43 h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, aux_sym_378 (c • a) ![E₁, E₂] = fun ω => c * aux_sym_378 a ![E₁, E₂] ω := fun c a => by
    simp [aux_eq_lem_3432, mul_add, mul_assoc]
  have add : ∀ a b, aux_sym_378 (a + b) ![E₁, E₂] = fun ω => aux_sym_378 a ![E₁, E₂] ω + aux_sym_378 b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [aux_eq_lem_3432, Pi.add_apply]
    ring
  refine (of_matrix_zmod_lem_18 {0} (fun g => AuxNs2909 (aux_sym_352 (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])) ∧
    q (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (aux_sym_378 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [aux_eq_lem_3432] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.aux_sym_4519 fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.aux_sym_4519 fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.aux_sym_303 h hG β u.aux_decl_90, e]
    · rw [← e]
      exact congrArg _ (hy.aux_sym_303 h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.aux_lem_5600 id).swap, ?_⟩
    rw [← e, aux_sym_7494, aux_sym_7494 (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.aux_lem_5600 (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.aux_lem_5600 (p * ·)).swap, ?_⟩
      rw [← e, aux_sym_7494, aux_sym_7494 (q _)]
      simpa using le.aux_lem_143 hy.aux_sym_2841.eqv hq.aux_sym_2841.eqv p u.swap
theorem Lift.aux_lem_5479 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => aux_sym_1611 p 0 (g 0 0) = 0
      | (s : ZMod p) => aux_sym_1611 p 0 (g 0 1) = s * aux_sym_1611 p 0 (g 0 0)) :
    q (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (aux_sym_378 (g 1) ![E₁, E₂]) =
      aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ aux_sym_1611 p 0 (g' 0 1) = 0 ∧
      ∀ i, aux_sym_378 (g i) ![E₁, E₂] = aux_sym_378 (g' i) ![aux_sym_4010 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.eq_of_matrix_zmod_lem_40 h hG (aux_lem_14401 hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [aux_eq_lem_3432, aux_sym_4010, aux_sym_8286, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change aux_sym_1611 p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [eq_of_zmod_lem_220] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [aux_eq_lem_3432, aux_sym_4010, aux_sym_8286]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.aux_sym_11003 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs3858 (q L) ∧ AuxNs3858 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.aux_sym_9678; omega
  refine ⟨(aux_sym_7087.aux_sym_1611 hL.aux_decl_90 hp (aux_sym_10382 hq.aux_sym_8338) (hq.aux_sym_3679 L hL.aux_decl_90)).2, ?_⟩
  have one : ∀ α, aux_sym_378 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, aux_eq_lem_3432]
  have digit : ∀ α i, aux_sym_623 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      aux_sym_1611 p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, aux_sym_623, aux_sym_378, eq_of_zmod_lem_220, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![aux_sym_7499 η l j ϱ γ, aux_sym_7499 η l j h_step_25787 γ']
  have aux_sym_8338 : ∀ α i, aux_sym_5666 p (c α i) := Fin.forall_fin_two.2 ⟨aux_sym_10382 hq.aux_sym_8338, aux_sym_10382 hq'.aux_sym_8338⟩
  have aux_sym_3679 := aux_sym_7565 (D := D) hL.aux_sym_2781 1 isUnit_one c aux_sym_8338 ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.aux_sym_2841.eqv.aux_sym_35 hL.aux_decl_90, hq'.aux_sym_2841.eqv.aux_sym_35 hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.aux_sym_3679 L hL.aux_decl_90, hq'.aux_sym_3679 L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.of_zmod_lem_277
  have tail := D.aux_sym_11003 hp hL.of_zmod_lem_277 (fun a => c a.1 a.2) fun a => aux_sym_8338 a.1 a.2
  rw [flat.finset_eq_lem_2 fun a => mem _ a (aux_sym_8338 _ _)] at tail
  rw [eq_of_finset_lem_130 zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at aux_sym_3679
  simp only [digit, fun α => flat.finset_eq_lem_163 (w := fun i => D.aux_sym_2265 (c α i) (aux_sym_1611 p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (aux_sym_8338 α i)] at aux_sym_3679
  obtain ⟨law, norm, -⟩ := aux_sym_3679.aux_decl_3
  change AuxNs3858 (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [AuxNs3858, law, norm]
  exact tail
end AuxNs5555

end aux_sym_4249.aux_sym_1256

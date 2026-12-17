import Proofs.Metric.ZmodPrimeDist9
import Proofs.ZMod.ZmodPrimeNnreal3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_4366

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}

private theorem eq_of_zmod_lem_262 {m : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod m) : aux_decl_292 E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [aux_decl_292]

private theorem eq_of_zmod_lem_137 {m : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod m) : aux_decl_292 E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [aux_decl_292]

private theorem of_zmod_lem_65 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_lem_29502 hL (zmod_bijective_lem_7 j))

private theorem of_nnreal_lem_356 {c : ℝ≥0} {x : aux_sym_6687 W j} (hx : AuxStruct273 x) : AuxStruct273 (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  · simp only [pre]
    rw [aux_sym_5795, smul_comm, aux_sym_7913 g e.1, hx.eqv g _ L₁]
    rfl
  · exact (aux_eq_lem_716 ind ((aux_lem_13361 e.1).smul c) ((aux_lem_5172 _).1.smul c _ (aux_sym_9660 e.1)) (hx.eqv.aux_sym_35 L₁)).2
      (hx.aux_sym_3123 _ L₁)

omit [W.IsDense] in
private theorem of_nnreal_lem_343 (c : ℝ≥0) : AuxStruct273 fun E : aux_sym_1797 → ZMod (p ^ j) => c • aux_sym_9505 W E :=
  ⟨fun g E hE => by rw [smul_comm, aux_sym_7913 g hE.1], fun _ hE => (aux_lem_13361 hE.1).smul c⟩

omit [W.IsDense] in
private theorem zmod_eq_of_nnreal_lem_2 (c : ℝ≥0) {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    pre c (fun E : aux_sym_1797 → ZMod (p ^ j) => c • aux_sym_9505 W E) L = c • aux_sym_9505 W L := by
  have split : aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) :=
    (aux_eq_lem_12077 (fun _ _ e => (zmod_bijective_lem_7 j).1 e) (aux_lem_24822 (fun y => (aux_sym_1611 p 0 y, aux_sym_5456 p j y)) L)).trans
      (aux_sym_9780 (of_zmod_lem_65 hL).2.2).1
  simp only [pre]
  rw [split, aux_sym_7451]

private theorem of_nnreal_lem_247 (h_step_25942 : primeNnrealDef_7) {c : ℝ≥0} {x x' : aux_sym_6687 W j} (hx : AuxStruct273 x) (hF : Le x fun E => c • aux_sym_9505 W E)
    (hx' : AuxStruct273 x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h_step_25942 hx hF hx' L L' hL 1
  have zero := h_step_25942 hx hF hx' L L' hL 0
  rw [eq_of_zmod_lem_262, eq_of_zmod_lem_262, h _ _ (aux_lem_18343 hL (aux_lem_21441 j) (aux_lem_21441 j))] at one
  rw [eq_of_zmod_lem_137, eq_of_zmod_lem_137] at zero
  rw [one, zero]

theorem aux_lem_12777 (h_step_32103 : primeNnrealDef_7) : primeNnrealDef_6 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨of_nnreal_lem_356 hx, fun L L' hL => ?_, fun x' hx' h => of_nnreal_lem_247 h_step_32103 hx hF hx' h⟩
  have := of_nnreal_lem_247 h_step_32103 hx hF (of_nnreal_lem_343 c) hF L L' hL
  rwa [zmod_eq_of_nnreal_lem_2 c (aux_sym_3104.1 hL).2.1] at this

end aux_sym_5167.E.AuxNs6906

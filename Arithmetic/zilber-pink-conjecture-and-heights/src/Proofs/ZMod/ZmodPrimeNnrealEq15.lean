module
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureZmodPrimeLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem eq_of_zmod_lem_222 {m : ℕ} (E : σ → aux_sym_1797 → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (h_step_32410 : i' ≠ j)
    (h_step_11210 : j' ≠ i) (s χ : ZMod m) :
    zmodDef_11 (zmodDef_11 E i' j' χ) i j s = zmodDef_11 (zmodDef_11 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [zmodDef_11, Function.update_of_ne hi'i.symm, Function.update_of_ne h_step_32410.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [zmodDef_11, Function.update_of_ne hi'i, Function.update_of_ne h_step_11210]
    · simp [zmodDef_11, Function.update_of_ne hα, Function.update_of_ne hα']

theorem eq_of_zmod_lem_114 (hb : ∀ α, AuxNs5949 n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (h_step_51704 : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) :
    Cone.aux_decl_413 S n b (fun ω α => zmodDef_11 E i' j' χ α ω) = Cone.aux_decl_413 S n b (fun ω α => E α ω) := by
  have key := Cone.zmod_lem_109 S hb hi'j' 0 (fun m μ _ => by simp [h_step_51704]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [zmodDef_11]
  · simp [zmodDef_11, Function.update_of_ne hα]

theorem eq_of_zmod_lem_48 (hb : ∀ α, AuxNs5949 n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (h_step_32410 : i' ≠ j) (h_step_11210 : j' ≠ i)
    (h_step_12506 : j' ≠ j) (hi'j' : i' ≠ j') (h_step_51704 : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) :
    (AuxNs2909 fun ω α => zmodDef_11 E i' j' χ α ω) ∧
      Cone.aux_decl_413 S n b (fun ω α => zmodDef_11 E i' j' χ α ω) = Cone.aux_decl_413 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, zmodNnrealDef_33 S n b (zmodDef_11 E i' j' χ) i j s = zmodNnrealDef_33 S n b E i j s := by
  refine ⟨of_zmod_lem_68 hi'j' hE χ, eq_of_zmod_lem_114 S b hb hi'j' h_step_51704 χ E hE, fun s => ?_⟩
  unfold zmodNnrealDef_33
  rw [eq_of_zmod_lem_222 E hi'i h_step_32410 h_step_11210]
  exact eq_of_zmod_lem_114 S b hb hi'j' h_step_51704 χ _ (of_zmod_lem_68 hij hE _)

theorem of_zmod_list_lem_2 (hb : ∀ α, AuxNs5949 n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (h_step_51704 : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => zmodDef_11 F q.1 q.2.1 q.2.2) E
    (AuxNs2909 fun ω α => E' α ω) ∧ Cone.aux_decl_413 S n b (fun ω α => E' α ω) = Cone.aux_decl_413 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, zmodNnrealDef_33 S n b E' i j s = zmodNnrealDef_33 S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => h_step_51704 r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := eq_of_zmod_lem_48 S b hb hij h1 h2 h3 h4 hq (h_step_51704 q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end aux_sym_9833.Field

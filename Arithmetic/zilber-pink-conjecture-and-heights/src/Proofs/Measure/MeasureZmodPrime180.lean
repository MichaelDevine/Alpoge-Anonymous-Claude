module
public import Proofs.Measure.MeasureZmodPrime193
public import Proofs.General.CardExists2
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem aux_lem_26458 {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) := by
  intro g hg
  rw [aux_sym_5795, hx g hg, hy g hg]

theorem sum_eq_of_list_lem_2 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : AuxNs2909 Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, aux_sym_34 Z (u i)) :
    aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      aux_sym_6129 (aux_sym_9505 W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => aux_sym_6129 (aux_sym_9505 W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => aux_sym_9332 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨aux_lem_26458 hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [aux_eq_lem_5648 aux_sym_5944 hi h₁, h₂]

theorem sum_le_lem_65 (hA : ∀ α, AuxNs5949 n (A α)) (hF : AuxNs2909 F) (B : aux_sym_788) :
    -(∑ α, aux_sym_127 p n (A α)) ≤ aux_sym_6129 (aux_decl_413 S n A F) (B.aux_sym_191 W) := by
  classical
  have h_step_32127 : ∀ α, AuxNs2909 fun ω => F ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.aux_decl_574 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := AuxNs2796.of_finset_lem_311 B.g hd
  have hneg : B.aux_sym_191 W = (⟨B.g, K \ B.I⟩ : aux_sym_788).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W :=
    (hsplit.aux_sym_1207 (W := W)).2.2
  have step₁ : aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) +
      aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W) ≤ aux_sym_6129 (aux_decl_413 S n A F) (B.aux_sym_191 W) := by
    rw [hneg]
    exact aux_lem_27896 _ _ _
  have hloc : Loc (aux_decl_574 B.g (aux_sym_9859 (K \ B.I))) := (of_finset_lem_390 _).aux_decl_574 B.g
  have h_step_13645 : AuxNs3134 ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) := by
    rw [aux_sym_788.aux_sym_155, aux_sym_7913 B.g (of_finset_lem_390 _)]
    exact (aux_sym_9660 hloc).aux_lem_32935 hloc
  have step₂ : 0 ≤ aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) := by
    rw [aux_sym_876]
    refine le_trans ?_ (sum_lem_175 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [aux_sym_876]
    exact aux_lem_3482 S (hA α) (h_step_32127 α) h_step_13645
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).Is (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (aux_sym_788.aux_decl_51 (B.I ∪ (K \ B.I))).Is (aux_sym_9859 (B.I ∪ (K \ B.I))) :=
      aux_sym_1069.iff_of_finset_lem_31.2 (eq_of_finset_lem_348 _)
    simpa [aux_sym_788.move, aux_sym_788.aux_decl_51] using aux_sym_1069.aux_lem_25213 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : aux_sym_1797, aux_sym_9859 (B.I ∪ (K \ B.I)) ν = aux_sym_9859 (B.I ∪ (K \ B.I)) ν' →
      aux_decl_574 B.g⁻¹ F ν = aux_decl_574 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_step_19710 : aux_sym_9859 K ν = aux_sym_9859 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← eq_of_finset_lem_437 hK ν, ← eq_of_finset_lem_437 hK ν', h_step_19710]
  have h_step_50040 : auxDef_10189 F (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = aux_decl_574 B.g (aux_decl_574 B.g⁻¹ F) ω := by rw [aux_eq_lem_2021]
      _ = aux_decl_574 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = aux_decl_574 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = aux_decl_574 B.g (aux_decl_574 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [aux_eq_lem_2021]
  have h_step_23016 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_7508 (aux_decl_413 S n A F) :=
    ((aux_lem_11205 S hA hF).mono h_step_50040).on hIs.ge
  have h_step_24877 : aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).top W) +
      aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W) = 0 :=
    ((aux_sym_788.aux_sym_2786 (W := W) _).aux_sym_6701 _).1 (aux_sym_788.aux_lem_21342 h_step_23016)
  have h_step_2853 : AuxNs2909 (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := (of_finset_lem_335 _).aux_decl_574 B.g
  have h_step_40667 : ∀ α, auxDef_10189 (fun ω => F ω α) (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (h_step_50040 ω ω' h) α
  have h_step_42243 : ∀ α, aux_sym_6129 (aux_sym_9505 W (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I))))) (zmodPrimeNnrealDef_6 S n (A α) fun ω => F ω α) =
      aux_sym_127 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := aux_exists_lem_99 h_step_2853 (h_step_32127 α) (h_step_40667 α)
    rw [aux_eq_lem_12077 h₂ h₁]
    exact aux_eq_lem_3433 S (hA α) (h_step_32127 α) hind
  have h_step_44203 : aux_sym_6129 (aux_decl_413 S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).top W) = ∑ α, aux_sym_127 p n (A α) := by
    rw [hIs.top, aux_sym_876]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, aux_sym_34 (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I))))
        (zmodPrimeNnrealDef_6 S n (A α) fun ω => F ω α) :=
      fun α _ => ((aux_sym_460 S (hA α)).eqv.aux_sym_35 (h_step_32127 α)).mono (h_step_40667 α)
    have h := (sum_eq_of_list_lem_2 h_step_2853 (fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => F ω α) _ hfix).2
    show aux_sym_6129 _ (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => F ω α) = _
    rw [aux_sym_4518, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => h_step_42243 α
  linarith

end aux_sym_9833.Cone

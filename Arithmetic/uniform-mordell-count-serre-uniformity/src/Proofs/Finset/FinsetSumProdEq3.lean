module

public import Proofs.Finset.FinsetSumProd5
import Proofs.Finset.FinsetSumProd3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs3701
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → AuxNs119)

private theorem sum_eq_lem_434 (q : V → Fin m) (v : V) :
    sumDef_135 y (auxDef_4628 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((auxDef_4628 q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold auxDef_4628
    split_ifs <;> simp [add_smul]
  simp [sumDef_135, h, sum_add_distrib]

private def auxDef_252 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem sum_le_lem_395 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (aux_sym_2072 (auxDef_252 G) (sumDef_135 y)) ≤ ∑ t, F.val (aux_sym_2072 (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.aux_sym_81 (T := aux_decl_529 B) (AuxNs451.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.aux_decl_529 B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.le_of_prod_lem_5 (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.aux_decl_183 (aux_sym_2072 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (aux_sym_2072 (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : aux_sym_311 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (auxDef_4628 q v, v) = r q a v then 1 else 0

private theorem aux_lem_28456 : AuxNs6390.Loc (fun s : aux_sym_311 V m => sumDef_135 y s.1) (sumDef_135 y) (kernel r θ) := by
  classical
  unfold kernel
  refine AuxNs6390.Loc.mul (AuxNs6390.Loc.aux_decl_100 _ fun s _ => AuxNs6390.AuxNs3781.aux_decl_367 (p := sumDef_135 y s.1) fun x x' w w' hx hw => ?_)
    (AuxNs6390.Loc.aux_decl_100 _ fun q _ => AuxNs6390.AuxNs3781.aux_decl_367 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (auxDef_4628 q v, v) (sum_eq_lem_434 y q v)]

private theorem aux_iff_lem_706 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => auxDef_12243 r z x s.1 s.2) ↔
      (∀ s : aux_sym_311 V m, w s.1 = x s) ∧ ∀ q v, w (auxDef_4628 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨aux_eq_lem_15300 r z x, aux_eq_lem_7342 r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, auxDef_4628 q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, aux_eq_lem_7342]
    · exact (h1 ⟨(t, v), ht⟩).trans (aux_eq_lem_15300 r z x ⟨(t, v), ht⟩).symm

private theorem aux_eq_lem_16100 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    aux_sym_10858 r θ G = AuxNs6390.aux_decl_539 (kernel r θ) (auxDef_252 G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => auxDef_12243 r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [aux_iff_lem_706, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [AuxNs6390.aux_decl_539, hK, sum_mul]
  rw [sum_comm]
  simp [aux_sym_10858, auxDef_252]

theorem sum_le_lem_27 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : aux_sym_10858 r θ G ≠ 0) :
    F.val (aux_sym_2072 (aux_sym_10858 r θ G) fun s => sumDef_135 y s.1) ≤ ∑ t, F.val (aux_sym_2072 (G t) y) := by
  refine le_trans ?_ (sum_le_lem_395 y F G (aux_ne_zero_lem_174 r θ h))
  rw [aux_eq_lem_16100]
  exact AuxNs6390.aux_le_lem_177 F.toAuxStruct18 (aux_lem_28456 r θ y) _

end aux_sym_4249.AuxNs65.AuxNs3701

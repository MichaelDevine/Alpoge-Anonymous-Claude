module

public import Proofs.Finset.FinsetSumProd14
import Proofs.Finset.FinsetSumProd12

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs3701
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → AuxNs119)

private theorem sum_eq_lem_434 (q : V → Fin m) (v : V) :
    sumDef_135 y (auxDef_4628 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((auxDef_4628 q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [auxDef_4628, hu, add_smul]
  simp [sumDef_135, h, sum_sub_distrib]

private def auxDef_252 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem sum_le_lem_395 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (aux_sym_2072 (auxDef_252 G) (sumDef_135 y)) ≤ ∑ t, F.val (aux_sym_2072 (G t) y) := by
  have hr : AuxNs451 (auxDef_252 G)
      (aux_decl_529 fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    AuxNs451.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.aux_sym_81 hr _).trans ?_
  rw [F.toAuxStruct18.aux_decl_529 _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.le_of_prod_lem_5 (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.aux_decl_183 (aux_sym_2072 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [sumDef_135, add_comm]

open Classical in
private def kernel (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : aux_sym_311 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (auxDef_4628 q v, v) = r q a v then 1 else 0

private theorem aux_lem_28456 :
    AuxNs6390.Loc (fun s : aux_sym_311 V m => sumDef_135 y s.1) (sumDef_135 y) (kernel r θ) := by
  classical
  refine (AuxNs6390.Loc.mul (AuxNs6390.Loc.aux_decl_100 univ fun s _ =>
    AuxNs6390.AuxNs3781.aux_decl_367 (p := sumDef_135 y s.1) ?_) (AuxNs6390.Loc.aux_decl_100 univ fun q _ =>
    AuxNs6390.AuxNs3781.aux_decl_367 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (auxDef_4628 q v, v) = b' (auxDef_4628 q v, v) := fun v => hb _ (sum_eq_lem_434 y q v)
    simp only [e]

private theorem aux_iff_lem_706 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => auxDef_12243 r z x s.1 s.2) ↔
      (∀ s : aux_sym_311 V m, w s.1 = x s) ∧ ∀ q v, w (auxDef_4628 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨aux_eq_lem_15300 r z x, fun q v => aux_eq_lem_7342 r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, auxDef_4628 q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, aux_eq_lem_7342]
    · exact (h1 ⟨(t, v), h⟩).trans (aux_eq_lem_15300 r z x ⟨(t, v), h⟩).symm

private theorem aux_eq_lem_16100 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    aux_sym_10858 r θ G = AuxNs6390.aux_decl_539 (kernel r θ) (auxDef_252 G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => auxDef_12243 r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, aux_iff_lem_706]
    split_ifs <;> simp_all
  simp only [AuxNs6390.aux_decl_539, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [aux_sym_10858, auxDef_252]

theorem sum_le_lem_27 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : aux_sym_10858 r θ G ≠ 0) :
    F.val (aux_sym_2072 (aux_sym_10858 r θ G) fun s => sumDef_135 y s.1) ≤ ∑ t, F.val (aux_sym_2072 (G t) y) := by
  rw [aux_eq_lem_16100]
  exact (AuxNs6390.aux_le_lem_177 F.toAuxStruct18 (aux_lem_28456 r θ y) _).trans
    (sum_le_lem_395 y F G (aux_ne_zero_lem_174 r θ h))

end aux_sym_4249.AuxNs65.AuxNs3701

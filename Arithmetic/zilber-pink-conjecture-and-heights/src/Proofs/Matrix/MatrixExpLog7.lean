module

public import Proofs.Matrix.MatrixExpLog8
import Proofs.Finset.ExpLogFinsetLe17
import Proofs.Norm.NormOption

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

def aux_sym_17 (δ : ℝ) : AuxNs119 := !₂[-δ, 0]

def auxDef_12870 (δ : ℝ) : Fin 2 → AuxNs119 := ![aux_sym_17 δ, aux_sym_17 δ + !₂[0, 1]]

def aux_sym_889 : Fin 2 → AuxNs119 := ![0, 0 + !₂[0, 1]]

private theorem aux_sym_8112 : aux_sym_889 = ![0, !₂[0, 1]] := by
  simp [aux_sym_889]

private theorem aux_eq_lem_4904 (δ : ℝ) : auxDef_12870 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxDef_12870, aux_sym_17]

private theorem aux_eq_lem_15034 {δ : ℝ} (hδ : 0 ≤ δ) : aux_sym_9435 (Sum.elim aux_sym_889 (auxDef_12870 δ)) - aux_sym_9435 aux_sym_889 = δ :=
    by
  have h : Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, aux_sym_8112, aux_eq_lem_4904]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : AuxNs119) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [aux_eq_lem_2359 _ _ h, aux_lem_21165 (by linarith) (by linarith) zero_le_one, aux_sym_8112, dist_eq_lem_102,
    dist_comm, dist_zero_right, AuxNs5795.norm_eq_lem_122]
  simp; ring

private theorem aux_le_lem_4319 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → AuxNs119) {u v : V} (hu
    : y u = 0)
    (aux_sym_6589 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ aux_sym_9435 (Sum.elim y (auxDef_12870 δ)) - aux_sym_9435 y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → AuxNs119), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (aux_eq_lem_15034 hδ).symm.trans_le ?_
  rw [aux_eq_lem_11216, aux_eq_lem_11216, aux_eq_lem_11216, aux_eq_lem_11216]
  refine AuxNs5795.aux_le_lem_970 (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, aux_sym_3581 θ (y w) ≤ aux_decl_429 (Set.range (Sum.elim y (auxDef_12870 δ))) θ :=
    fun w => AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : aux_decl_429 (Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ))) θ ≤ aux_decl_429 (Set.range aux_sym_889) θ := by
      refine AuxNs5795.aux_le_lem_3019 fun w => ?_
      rcases w with i | i
      · exact AuxNs5795.aux_le_lem_9286 _ i θ
      · refine le_trans ?_ (AuxNs5795.aux_le_lem_9286 _ i θ)
        rw [aux_sym_8112, aux_eq_lem_4904]
        fin_cases i <;> simp [aux_sym_3581] <;> nlinarith [mul_nonneg hδ hc]
    linarith [AuxNs5795.aux_le_lem_3019 hyL]
  ·
    have h1 : aux_decl_429 (Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ))) θ ≤
        aux_decl_429 (Set.range (Sum.elim y (auxDef_12870 δ))) θ := by
      refine AuxNs5795.aux_le_lem_3019 fun w => ?_
      rcases w with i | i
      · rw [aux_sym_8112]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [aux_sym_6589] using hyL v
      · exact AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (Sum.inr i) θ
    have h2 : aux_decl_429 (Set.range y) θ ≤ aux_decl_429 (Set.range aux_sym_889) θ := by
      refine AuxNs5795.aux_le_lem_3019 fun w => ?_
      rw [aux_sym_8112, AuxNs5795.aux_eq_lem_10107]
      exact AuxNs5795.aux_le_lem_2434 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem aux_eq_lem_5736 {δ : ℝ} (hδ : 0 ≤ δ) {t t' : AuxNs119} (h : t' = aux_sym_17 δ + t) :
    aux_sym_9435 (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - aux_sym_9435 (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [aux_eq_lem_2359 _ _ hr, dist_eq_lem_102, aux_eq_zero_lem_1873, h, add_comm, dist_self_add_right,
    AuxNs5795.norm_eq_lem_122]
  simp [aux_sym_17, Real.sqrt_sq hδ]

private theorem aux_mem_lem_2793 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : AuxNs119) ∈ segment ℝ (aux_sym_17 δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [aux_sym_17]; field_simp; ring
  · simp [aux_sym_17]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def aux_sym_3354 (x : Fin q → ℝ) (r : Fin q) : AuxNs119 := !₂[x r, 0]

abbrev aux_sym_1076 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : AuxNs119) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : aux_sym_10314 :=
  aux_sym_5631 1 (fun k => aux_sym_5217 n p₀ (aux_sym_3354 (z k)) (d k)) (fun i => aux_sym_5217 n p₀ (aux_sym_3354 (x i)) (c i)) m

abbrev matrixDef_170 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : AuxNs119) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × AuxNs2091 n → ∀ v, (aux_sym_1076 n m p₀ z d x c).X v :=
  auxDef_13626 1 m (fun k => optionDef_132 p₀ (aux_sym_3354 (z k)) (d k)) fun i => optionDef_132 p₀ (aux_sym_3354 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem aux_lem_31390 (p₀ : AuxNs119) : AuxNs1640 (aux_sym_1076 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (matrixDef_170 n m p₀
    z d x c) :=
  aux_lem_1055 _ _ (fun _ => aux_lem_7894 _ _ _) fun _ => aux_lem_7894 _ _ _

theorem log_card_lem_8 (p₀ : AuxNs119) (σ) : (aux_sym_1076 n m p₀ z d x c).aux_decl_350 (matrixDef_170 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (AuxNs2091 n)) := by
  rw [log_card_lem_17, aux_eq_lem_517, aux_eq_lem_517]

private theorem aux_eq_lem_10076 {A : Type} {a : ι → aux_sym_340 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : optionDef_78 a ψ (i, ω) l = optionDef_78 a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem aux_lem_32266 (p₀ : AuxNs119) :
    AuxNs6446 (aux_sym_1076 n m p₀ z d x c) (matrixDef_170 n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      AuxNs6446 (aux_sym_1076 n m p₀ z d x c) (matrixDef_170 n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨aux_lem_3890 (ψ := fun i => optionDef_132 p₀ (aux_sym_3354 (x i)) (c i)) (b := fun k => aux_sym_5217 n p₀ (aux_sym_3354 (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    aux_lem_11852 (χ := fun k => optionDef_132 p₀ (aux_sym_3354 (z k)) (d k)) (a := fun i => aux_sym_5217 n p₀ (aux_sym_3354 (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev matrixDef_343 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : aux_sym_10314 :=
  ext (aux_sym_1076 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (matrixDef_170 n m 0 z d x c) Prod.snd (auxDef_12870 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (AuxNs2091 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem exp_log_le_lem_11 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (aux_sym_1076 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (AuxNs2091 n)) / G) ≤
      (matrixDef_343 n m δ z d x c).ex F G := by
  have hV := aux_le_lem_4319 hδ (aux_sym_1076 n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (AuxNs1640.exp_log_le_lem_81 (I := κ × ι) (M := AuxNs2091 n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (aux_lem_31390 m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((aux_lem_32266 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (auxDef_12870 δ) hG)
    · gcongr
    · unfold aux_sym_10314.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [matrixDef_170, auxDef_13626, optionDef_78, optionDef_132] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [matrixDef_170, auxDef_13626, optionDef_78, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [matrixDef_170, auxDef_13626, optionDef_78, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [aux_sym_1076, aux_sym_5631, aux_sym_307, aux_sym_340.aux_sym_7739, aux_sym_5217, aux_sym_3354,
      aux_sym_10314.up, hz, hx]

theorem exp_log_le_lem_31 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_343 n m δ z d x c).ex F G ≤
      (aux_sym_1076 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (AuxNs2091 n)) / G) := by
  have h := (aux_lem_31390 (n := n) m z d x c 0).exp_log_le_lem_65 F Prod.snd aux_sym_889 (fun u => ?_) (auxDef_12870 δ) hG
  · rwa [aux_eq_lem_15034 hδ] at h
  fin_cases u
  · exact (aux_lem_32266 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (aux_lem_32266 (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev auxDef_11192 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : aux_sym_340 (AuxNs2091 n) :=
  (aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 x) c).aux_decl_346 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev auxDef_8101 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : AuxNs2091 n → ∀ l, (auxDef_11192 n δ x c).X l
    :=
  auxDef_10357 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (optionDef_132 (aux_sym_17 δ) (aux_sym_3354 x) c)

theorem aux_lem_13333 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (auxDef_11192 n δ x c).AuxNs1515 (aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 x) c) := by
  obtain ⟨h_step_36316⟩ := ‹Nonempty (AuxNs2091 n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update h_step_36316 i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (aux_mem_lem_2793 (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (aux_lem_7894 (aux_sym_17 δ) (aux_sym_3354 x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [optionDef_132]

theorem exp_le_lem_355 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrixDef_343 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let h_step_33259 := fun k => auxDef_8101 n δ (z k) (d k - e)
  let h_step_40457 := fun i => auxDef_8101 n δ (x i) (c i - e)
  have hcol : AuxNs6446 _ (auxDef_13626 1 m h_step_33259 h_step_40457) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (aux_sym_7578 (φ := auxDef_13626 1 m h_step_33259 h_step_40457) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (aux_lem_3890 (χ := h_step_33259) (ψ := h_step_40457) (aux_sym_5829 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have aux_sym_10077 : AuxNs6446 _ (auxDef_13626 1 m h_step_33259 h_step_40457) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (aux_sym_7578 (φ := auxDef_13626 1 m h_step_33259 h_step_40457) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (aux_lem_11852 (χ := h_step_33259) (ψ := h_step_40457) (aux_sym_5829 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (aux_lem_14794 (μ := fun σ => m σ.1.1 σ.1.2) (φ := matrixDef_170 n m 0 z d x c)
    Prod.snd (auxDef_12870 δ)).aux_lem_7908 (aux_lem_1055 1 m (χ := h_step_33259) (ψ := h_step_40457) (fun _ => (aux_lem_7894 _ _
        _).aux_decl_346 _ _ _)
      fun _ => (aux_lem_7894 _ _ _).aux_decl_346 _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact le_of_matrix_lem_90 F hG (fun k => aux_lem_13333 hδ (hz k) _) (fun i => aux_lem_13333 hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact aux_sym_10077.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact aux_sym_10077.mono fun _ _ h => aux_eq_lem_10076 (a := fun k => aux_sym_5217 n 0 (aux_sym_3354 (z k)) (d k))
        (fun k => optionDef_132 0 (aux_sym_3354 (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (aux_sym_7578 (φ := auxDef_13626 1 m h_step_33259 h_step_40457) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => aux_eq_lem_10076 (a := fun i => aux_sym_5217 n 0 (aux_sym_3354 (x i)) (c i))
        (fun i => optionDef_132 0 (aux_sym_3354 (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (aux_sym_7578 (φ := auxDef_13626 1 m h_step_33259 h_step_40457) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (aux_lem_3890 (χ := h_step_33259) (ψ := h_step_40457) (aux_sym_5829 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (aux_lem_11852 (χ := h_step_33259) (ψ := h_step_40457) (aux_sym_5829 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [h_step_33259, h_step_40457, aux_eq_lem_855, log_card_lem_17, aux_eq_lem_15399, aux_eq_lem_517]
    linarith

theorem exp_log_le_lem_133 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrixDef_343 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × AuxNs2091 n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := auxDef_10479 (aux_sym_1076 n m 0 z d x c) μ (matrixDef_170 n m 0 z d x c) Prod.snd (auxDef_12870 δ)
  let a₂ := ext (matrixDef_343 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => aux_sym_17 δ
  let φ₂ := auxDef_10479 (matrixDef_343 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => aux_sym_17 δ
  let φ₃ := auxDef_10479 a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => aux_sym_17 δ + !₂[0, 1]
  have k₀ := aux_lem_32266 (n := n) m z d x c 0
  have e₂ := (aux_lem_14794 (μ := μ) (φ := matrixDef_170 n m 0 z d x c) Prod.snd
    (auxDef_12870 δ)).exp_log_le_lem_65 F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => aux_sym_17 δ) hG
  have e₃ := (aux_lem_14794 (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => aux_sym_17 δ).exp_log_le_lem_65 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => aux_sym_17 δ + !₂[0, 1]) hG
  have h_step_37854 : AuxNs6446 _ φ₃ (aux_sym_17 δ) Prod.snd := ((aux_sym_5785 _ _ 0).ext _ _).ext _ _
  have hA1 : AuxNs6446 _ φ₃ (aux_sym_17 δ + !₂[0, 1]) Prod.snd :=
    ((aux_sym_5785 _ _ 1).ext _ _).ext _ _
  have hB0 : AuxNs6446 _ φ₃ (aux_sym_17 δ) fun σ => some σ.1.2 := (aux_sym_5785 _ _ ()).ext _ _
  have hB1 : AuxNs6446 _ φ₃ (aux_sym_17 δ + !₂[0, 1]) fun σ => some σ.1.1 := aux_sym_5785 _ _ ()
  rw [aux_eq_lem_5736 hδ (add_zero _).symm] at e₂
  rw [aux_eq_lem_5736 hδ (congrArg (aux_sym_17 δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (aux_lem_31390 m z (fun k => d k - e) x (fun i => c i - e) (aux_sym_17 δ)).aux_lem_7908
    (aux_lem_14794 (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => aux_sym_17 δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => aux_eq_lem_10076 (a := fun k => aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 (z k)) (d k - e))
        (fun k => optionDef_132 (aux_sym_17 δ) (aux_sym_3354 (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((aux_sym_7578 (φ := matrixDef_170 n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => aux_eq_lem_10076 (a := fun i => aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 (x i)) (c i - e))
        (fun i => optionDef_132 (aux_sym_17 δ) (aux_sym_3354 (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (h_step_37854 s s' h)
            (some ⟨i, none⟩)
    · exact ((((aux_sym_7578 (φ := matrixDef_170 n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, matrixDef_343, aux_eq_lem_855, log_card_lem_8]
    linarith

theorem aux_lem_9802 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (AuxNs2091 n))
    let L := (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (aux_sym_1076 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (AuxNs2091 n)) := by simp only [e]; ring
  have h1 := exp_log_le_lem_11 (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := exp_le_lem_355 (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := exp_log_le_lem_31 (n := n) F m z d x c hδ.le one_pos
  have h4 := exp_log_le_lem_133 (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end aux_sym_4249.AuxNs65.AuxNs2244

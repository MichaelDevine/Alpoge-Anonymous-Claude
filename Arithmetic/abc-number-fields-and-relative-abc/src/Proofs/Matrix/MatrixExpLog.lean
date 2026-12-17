module

public import Proofs.Matrix.MatrixExpLog2
import Proofs.Finset.ExpLogFinsetLe
import Proofs.Norm.NormOptionEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

def aux_sym_17 (δ : ℝ) : AuxNs119 := !₂[-δ, 0]

def auxDef_12870 (δ : ℝ) : Fin 2 → AuxNs119 := ![aux_sym_17 δ, aux_sym_17 δ + !₂[0, 1]]

def aux_sym_889 : Fin 2 → AuxNs119 := ![0, 0 + !₂[0, 1]]

private theorem aux_sym_8112 : aux_sym_889 = ![0, !₂[0, 1]] := by rw [aux_sym_889, zero_add]

private theorem aux_eq_lem_4904 (δ : ℝ) : auxDef_12870 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [auxDef_12870, aux_sym_17]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem aux_eq_lem_15034 {δ : ℝ} (hδ : 0 ≤ δ) : aux_sym_9435 (Sum.elim aux_sym_889 (auxDef_12870 δ)) - aux_sym_9435 aux_sym_889 = δ := by
  have h0 : (0 : AuxNs119) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, aux_sym_8112, aux_eq_lem_4904, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [aux_eq_lem_2359 _ _ hr, aux_lem_21165 (by linarith) (by linarith) zero_le_one, aux_sym_8112, dist_eq_lem_102,
    dist_zero_left, AuxNs5795.norm_eq_lem_122]
  simp
  ring

private theorem aux_le_lem_4319 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → AuxNs119) {u v : V} (hu : y u = 0)
    (aux_sym_6589 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ aux_sym_9435 (Sum.elim y (auxDef_12870 δ)) - aux_sym_9435 y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at aux_sym_6589
  conv_lhs => rw [← aux_eq_lem_15034 hδ]
  simp only [aux_eq_lem_11216]
  refine AuxNs5795.aux_le_lem_970 (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _)
    (AuxNs5795.aux_lem_113 _) fun θ => ?_
  have hmono : aux_decl_429 (Set.range y) θ ≤ aux_decl_429 (Set.range (Sum.elim y (auxDef_12870 δ))) θ :=
    AuxNs5795.aux_le_lem_3019 fun w => AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (.inl w) θ
  have h_step_5968 : aux_decl_429 (Set.range aux_sym_889) θ = max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, 1]) := by rw [aux_sym_8112, AuxNs5795.aux_eq_lem_10107]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : aux_decl_429 (Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ))) θ ≤ aux_decl_429 (Set.range aux_sym_889) θ := by
      refine AuxNs5795.aux_le_lem_3019 ?_
      rintro (i | i)
      · exact AuxNs5795.aux_le_lem_9286 aux_sym_889 i θ
      · rw [h_step_5968, aux_eq_lem_4904]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact AuxNs5795.aux_le_lem_2434 (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : aux_decl_429 (Set.range y) θ ≤ aux_decl_429 (Set.range aux_sym_889) θ := h_step_5968 ▸ AuxNs5795.aux_le_lem_3019 fun w =>
      AuxNs5795.aux_le_lem_2434 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : aux_decl_429 (Set.range (Sum.elim aux_sym_889 (auxDef_12870 δ))) θ ≤ aux_decl_429 (Set.range (Sum.elim y (auxDef_12870 δ))) θ := by
      refine AuxNs5795.aux_le_lem_3019 ?_
      rintro (i | i)
      · rw [aux_sym_8112]
        fin_cases i
        exacts [hu ▸ AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (.inl u) θ,
          aux_sym_6589 ▸ AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (.inl v) θ]
      · exact AuxNs5795.aux_le_lem_9286 (Sum.elim y (auxDef_12870 δ)) (.inr i) θ
    linarith

private theorem aux_eq_lem_5736 {δ : ℝ} (hδ : 0 ≤ δ) (t : AuxNs119) :
    aux_sym_9435 (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => aux_sym_17 δ + t) - aux_sym_9435 (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => aux_sym_17 δ + t) = Set.range ![0 + t, aux_sym_17 δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [aux_eq_lem_2359 _ _ hr, dist_eq_lem_102, aux_eq_zero_lem_1873, dist_add_right, dist_zero_left, AuxNs5795.norm_eq_lem_122]
  simp [aux_sym_17, Real.sqrt_sq hδ]

private theorem aux_mem_lem_2793 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : AuxNs119) ∈ segment ℝ (aux_sym_17 δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [aux_sym_17]; ring
  · simp [aux_sym_17]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def aux_sym_3354 (x : Fin q → ℝ) (r : Fin q) : AuxNs119 := !₂[x r, 0]

abbrev aux_sym_1076 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : AuxNs119) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : aux_sym_10314 :=
  aux_sym_5631 1 (fun k => aux_sym_5217 n p₀ (aux_sym_3354 (z k)) (d k)) (fun i => aux_sym_5217 n p₀ (aux_sym_3354 (x i)) (c i)) m

abbrev matrixDef_170 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : AuxNs119) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × AuxNs2091 n → ∀ v, (aux_sym_1076 n m p₀ z d x c).X v :=
  auxDef_13626 1 m (fun k => optionDef_132 p₀ (aux_sym_3354 (z k)) (d k)) fun i => optionDef_132 p₀ (aux_sym_3354 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem aux_lem_31390 (p₀ : AuxNs119) : AuxNs1640 (aux_sym_1076 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (matrixDef_170 n m p₀ z d x c) :=
  aux_lem_1055 1 m (fun _ => aux_lem_7894 _ _ _) fun _ => aux_lem_7894 _ _ _

theorem log_card_lem_8 (p₀ : AuxNs119) (σ) : (aux_sym_1076 n m p₀ z d x c).aux_decl_350 (matrixDef_170 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (AuxNs2091 n)) := by
  rw [log_card_lem_17, aux_eq_lem_517, aux_eq_lem_517]

private theorem aux_eq_lem_10076 {A : Type} {a : ι → aux_sym_340 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : optionDef_78 a ψ (i, ω) l = optionDef_78 a ψ (i', ω') l := by rw [hi, hω]

abbrev matrixDef_343 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : aux_sym_10314 :=
  ext (aux_sym_1076 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (matrixDef_170 n m 0 z d x c) Prod.snd (auxDef_12870 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (AuxNs2091 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem exp_log_le_lem_11 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (aux_sym_1076 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (AuxNs2091 n)) / G) ≤
      (matrixDef_343 n m δ z d x c).ex F G := by
  have hC := AuxNs1640.exp_log_le_lem_81 F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (aux_lem_31390 (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((aux_lem_3890 1 m (aux_sym_5829 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (auxDef_12870 δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (aux_sym_10314.aux_le_lem_863 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine aux_le_lem_4319 hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : AuxNs119, 0 ≤ p 0 → p 1 = 0 → let p' : AuxNs119 := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : AuxNs119, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → AuxNs119) (c : ℝ) l (ω ω' : AuxNs2091 n),
        optionDef_132 0 p c ω l = optionDef_132 0 p c ω' l → optionDef_132 0 p c (g • ω) l = optionDef_132 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : AuxNs2091 n → AuxNs2091 n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact aux_eq_lem_13680 (ψ := fun k ω => optionDef_132 (n := n) 0 (aux_sym_3354 (z k)) (d k) (g • ω))
        (ψ' := fun k => optionDef_132 (n := n) 0 (aux_sym_3354 (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact aux_eq_lem_13680 (ψ := fun i ω => optionDef_132 (n := n) 0 (aux_sym_3354 (x i)) (c i) (g • ω))
        (ψ' := fun i => optionDef_132 (n := n) 0 (aux_sym_3354 (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have aux_sym_6647 : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, aux_sym_6647 _ _, rfl, aux_sym_6647 _ _]

theorem exp_log_le_lem_31 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_343 n m δ z d x c).ex F G ≤
      (aux_sym_1076 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (AuxNs2091 n)) / G) := by
  have h := (aux_lem_31390 (n := n) m z d x c 0).exp_log_le_lem_65 F Prod.snd aux_sym_889 ?_ (auxDef_12870 δ) hG
  · rwa [aux_eq_lem_15034 hδ] at h
  · intro u
    fin_cases u
    · exact (aux_lem_3890 1 m (aux_sym_5829 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (aux_lem_11852 1 m (aux_sym_5829 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev auxDef_11192 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : aux_sym_340 (AuxNs2091 n) :=
  (aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 x) c).aux_decl_346 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev auxDef_8101 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : AuxNs2091 n → ∀ l, (auxDef_11192 n δ x c).X l :=
  auxDef_10357 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (optionDef_132 (aux_sym_17 δ) (aux_sym_3354 x) c)

theorem aux_lem_13333 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (auxDef_11192 n δ x c).AuxNs1515 (aux_sym_5217 n (aux_sym_17 δ) (aux_sym_3354 x) c) := by
  obtain ⟨h_step_36316⟩ := ‹Nonempty (AuxNs2091 n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, aux_sym_340.aux_sym_7606.aux_sym_169 _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update h_step_36316 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (aux_mem_lem_2793 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (aux_lem_7894 _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ h_step_36316]

theorem exp_le_lem_355 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrixDef_343 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => auxDef_8101 n δ (z k) (d k - e)
  let ψ := fun i => auxDef_8101 n δ (x i) (c i - e)
  let χ₀ := fun k => optionDef_132 (n := n) 0 (aux_sym_3354 (z k)) (d k)
  let h_step_36782 := fun i => optionDef_132 (n := n) 0 (aux_sym_3354 (x i)) (c i)
  have hM := aux_lem_1055 1 m (χ := χ) (ψ := ψ) (fun _ => (aux_lem_7894 _ _ _).aux_decl_346 _ _ _)
    fun _ => (aux_lem_7894 _ _ _).aux_decl_346 _ _ _
  refine ((aux_lem_14794 _ _).aux_lem_7908 hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (le_of_matrix_lem_90 F hG (fun k => aux_lem_13333 hδ (hz k) _) (fun i => aux_lem_13333 hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (aux_eq_lem_1730 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact aux_eq_lem_10076 χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => aux_eq_lem_13680 (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (aux_eq_lem_1730 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact aux_eq_lem_10076 h_step_36782 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => aux_eq_lem_13680 (ψ := h_step_36782) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (aux_eq_lem_1730 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (aux_eq_lem_1730 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [aux_eq_lem_855, log_card_lem_8, log_card_lem_17, aux_eq_lem_15399, aux_eq_lem_15399, aux_eq_lem_517, aux_eq_lem_517]
    linarith

theorem exp_log_le_lem_133 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrixDef_343 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => optionDef_132 (n := n) 0 (aux_sym_3354 (z k)) (d k)
  let h_step_36782 := fun i => optionDef_132 (n := n) 0 (aux_sym_3354 (x i)) (c i)
  let χ := fun k => optionDef_132 (n := n) (aux_sym_17 δ) (aux_sym_3354 (z k)) (d k - e)
  let ψ := fun i => optionDef_132 (n := n) (aux_sym_17 δ) (aux_sym_3354 (x i)) (c i - e)
  have h₁ := aux_lem_14794 (μ := fun σ => m σ.1.1 σ.1.2) (φ := matrixDef_170 n m 0 z d x c) Prod.snd (auxDef_12870 δ)
  have h₂ := aux_lem_14794 (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := auxDef_10479 _ (fun σ => m σ.1.1 σ.1.2) (matrixDef_170 n m 0 z d x c) Prod.snd (auxDef_12870 δ))
    (fun σ => some σ.1.2) fun _ : Unit => aux_sym_17 δ + 0
  have t₂ := h₁.exp_log_le_lem_65 F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => aux_sym_17 δ + 0) hG
  have t₃ := h₂.exp_log_le_lem_65 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => aux_sym_17 δ + !₂[0, 1]) hG
  rw [aux_eq_lem_5736 hδ] at t₂ t₃
  refine ((aux_lem_31390 m z _ x _ _).aux_lem_7908 (aux_lem_14794 _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact aux_eq_lem_10076 χ hk hω (some ⟨k, none⟩)
    · exact aux_eq_lem_13680 (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact aux_eq_lem_10076 ψ hi hω (some ⟨i, none⟩)
    · exact aux_eq_lem_13680 (ψ := ψ) (ψ' := h_step_36782) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [aux_eq_lem_855, aux_eq_lem_855, aux_eq_lem_855, log_card_lem_8, log_card_lem_8]
    linarith

theorem aux_lem_9802 [Nonempty (AuxNs2091 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (AuxNs2091 n))
    let L := (aux_sym_1076 n m (aux_sym_17 δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (aux_sym_1076 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (AuxNs2091 n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (exp_log_le_lem_11 F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (exp_le_lem_355 F m z d x c hδ hz hx e one_pos)
  have h2 := exp_log_le_lem_133 F (n := n) m z d x c hδ.le e one_pos
  have h3 := exp_log_le_lem_31 F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end aux_sym_4249.AuxNs65.AuxNs2244

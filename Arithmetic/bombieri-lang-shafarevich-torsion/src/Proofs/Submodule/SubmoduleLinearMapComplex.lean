import Proofs.Measure.MeasurableMeasureIntegrable23

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace aux_sym_7646.aux_sym_8701.aux_sym_8878
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (aux_sym_9180 : V)
def aux_sym_1921 : Prop := ∀ W : Submodule ℂ V, aux_sym_9180 ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def AuxNs3391 (D : V →L[ℂ] V) (φ : F → F) : Prop := D aux_sym_9180 = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def AuxNs5596 (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K aux_sym_9180 = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e aux_sym_9180} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem aux_sym_1952 (c : aux_sym_1921 e aux_sym_9180) {Z : V →L[ℂ] V} (h0 : Z aux_sym_9180 = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem aux_sym_121 (c : aux_sym_1921 e aux_sym_9180) (a : AuxNs3391 e aux_sym_9180 D φ) (b : AuxNs3391 e aux_sym_9180 D' φ') {ψ : F → F} (aux_sym_6713 : Γ aux_sym_9180 = aux_sym_9180) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| aux_sym_1952 c (by simp [a.1, b.1, aux_sym_6713]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem AuxNs3391.ext (c : aux_sym_1921 e aux_sym_9180) (a : AuxNs3391 e aux_sym_9180 D φ) (b : AuxNs3391 e aux_sym_9180 D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using aux_sym_121 (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem AuxNs3391.congr (a : AuxNs3391 e aux_sym_9180 D φ) (h : ∀ ξ, φ ξ = φ' ξ) : AuxNs3391 e aux_sym_9180 D φ' := funext h ▸ a
theorem AuxNs3391.add (a : AuxNs3391 e aux_sym_9180 D φ) (b : AuxNs3391 e aux_sym_9180 D' φ') : AuxNs3391 e aux_sym_9180 (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem AuxNs3391.smul (a : AuxNs3391 e aux_sym_9180 D φ) (c : ℂ) : AuxNs3391 e aux_sym_9180 (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem AuxNs3391.aux_sym_191 (a : AuxNs3391 e aux_sym_9180 D φ) : AuxNs3391 e aux_sym_9180 (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem AuxNs3391.aux_decl_27 (a : AuxNs3391 e aux_sym_9180 D φ) (b : AuxNs3391 e aux_sym_9180 D' φ') : AuxNs3391 e aux_sym_9180 (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem AuxNs3391.aux_sym_39 [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, AuxNs3391 e aux_sym_9180 (D j) (φ j)) : AuxNs3391 e aux_sym_9180 (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem AuxNs5596.mul (aux_sym_2758 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : AuxNs5596 e aux_sym_9180 K l) (ζ : F) : AuxNs3391 e aux_sym_9180 (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - aux_sym_2758 ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem AuxNs5596.ext (c : aux_sym_1921 e aux_sym_9180) (a : AuxNs5596 e aux_sym_9180 K l) (b : AuxNs5596 e aux_sym_9180 K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| aux_sym_1952 c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem AuxNs5596.aux_sym_113 (a : AuxNs5596 e aux_sym_9180 K l) (b : AuxNs5596 e aux_sym_9180 K' l') (s t : ℂ) : AuxNs5596 e aux_sym_9180 (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem AuxNs5596.aux_sym_39 [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, AuxNs5596 e aux_sym_9180 (K j) (l j)) (w : ι → ℂ) :
    AuxNs5596 e aux_sym_9180 (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem AuxNs5596.wt (c : aux_sym_1921 e aux_sym_9180) (b : AuxNs5596 e aux_sym_9180 K l) (a : AuxNs3391 e aux_sym_9180 D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| aux_sym_1952 c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem aux_sym_76 {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem aux_decl_178 {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem aux_decl_299 (h0 : D aux_sym_9180 = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod aux_sym_9180) = (L.length : ℂ) • L.prod aux_sym_9180 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod aux_sym_9180)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem aux_sym_3262 (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K aux_sym_9180 = 0 ∨ K ∈ L) : K (L.prod aux_sym_9180) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact aux_decl_178 (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem complex_eq_lem_257 (c : aux_sym_1921 e aux_sym_9180) (a : AuxNs3391 e aux_sym_9180 D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • aux_sym_9180 := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ aux_sym_9180) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem aux_sym_215 {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • aux_sym_9180) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod aux_sym_9180 := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, aux_sym_6544⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih aux_sym_6544 (a' j u) (fun k m => aux_decl_178 (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact aux_decl_178 (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => aux_decl_178 (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def aux_sym_7833 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem aux_sym_7833.mul (a : aux_sym_7833 q X Y) (b : aux_sym_7833 q X' Y') : aux_sym_7833 q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem aux_sym_7833.aux_sym_60 (a : aux_sym_7833 q X Y) (b : aux_sym_7833 q X' Y') : aux_sym_7833 q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem aux_sym_7833.aux_sym_39 [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, aux_sym_7833 q (X j) (Y j)) : aux_sym_7833 q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem aux_sym_7833.aux_sym_8482 (a : aux_sym_7833 q X X) (b : aux_sym_7833 q Y Y) : aux_sym_7833 q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    aux_sym_7833 q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def aux_sym_8188 (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem eq_of_complex_lem_158 (s : ℂ) : aux_sym_8188 ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem aux_decl_165 : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem aux_sym_10448 (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem aux_sym_664 : aux_sym_8188 ξ (-I) (I • w) = I * aux_sym_8188 ξ (-I) w ∧ aux_sym_8188 ξ I (I • w) = -I * aux_sym_8188 ξ I w := by
  simp only [eq_of_complex_lem_158, aux_decl_165, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem aux_decl_456 : ∑ j, aux_sym_8188 ξ (-I) (Pi.single j 1) * w j = aux_sym_8188 ξ (-I) w ∧ ∑ j, aux_sym_8188 ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = aux_sym_8188 ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [aux_sym_10448, (aux_sym_664 _ _).1]
    linear_combination -(re_add_im (w j)) * aux_sym_8188 ξ (-I) (Pi.single j 1)
  · rw [aux_sym_10448, (aux_sym_664 _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem aux_eq_lem_3568 (j : Fin n) : aux_sym_9322 j w = w j := rfl
theorem aux_eq_lem_3197 : aux_sym_4629 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem aux_eq_lem_3927 (X : E n →L[ℝ] E n) : aux_sym_19 X (I • w) = -(I • aux_sym_19 X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [aux_decl_165, map_neg, smul_comm I, smul_add I, aux_decl_165, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem aux_sym_2167 (j : Fin n) : aux_sym_8188 (aux_sym_9322 j) (-I) w = w j ∧ aux_sym_8188 (aux_sym_9322 j) I w = 0 ∧ aux_sym_8188 (aux_sym_4629 (aux_sym_9322 j)) (-I) w = 0 ∧ aux_sym_8188 (aux_sym_4629 (aux_sym_9322 j)) I w = starRingEnd ℂ (w j) := by
  simp only [eq_of_complex_lem_158, aux_eq_lem_3197, aux_eq_lem_3568, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : AuxNs3443 n V) (X : E n →L[ℝ] E n)
theorem complex_eq_lem_211 : G.aux_sym_1850 w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [AuxNs3443.aux_sym_1850, neg_smul, sub_eq_add_neg]
theorem aux_sym_5736 : AuxNs5596 G.e G.aux_sym_9180 (G.i w) fun ξ => ξ w := ⟨G.fld_1982 w, fun ξ => G.aux_sym_1143 ξ w⟩
theorem aux_sym_4640 : AuxNs5596 G.e G.aux_sym_9180 (G.aux_sym_1850 w) fun ξ => aux_sym_8188 ξ (-I) w := complex_eq_lem_211 w G ▸ (aux_sym_5736 w G).aux_sym_113 (aux_sym_5736 _ G) _ _
theorem aux_lem_29599 : AuxNs5596 G.e G.aux_sym_9180 (G.aux_sym_795 w) fun ξ => aux_sym_8188 ξ I w := (aux_sym_5736 w G).aux_sym_113 (aux_sym_5736 _ G) _ _
theorem aux_sym_572 : AuxNs3391 G.e G.aux_sym_9180 (∑ j, G.e (aux_sym_9322 j ∘L X) * G.a' j) fun ξ => aux_sym_8188 ξ (-I) ∘L X :=
  (AuxNs3391.aux_sym_39 fun j => (aux_sym_4640 _ G).mul G.aux_sym_2758 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (aux_decl_456 ξ (X y)).1
theorem aux_sym_3338 : AuxNs3391 G.e G.aux_sym_9180 (∑ j, G.e (aux_sym_4629 (aux_sym_9322 j) ∘L X) * G.b' j) fun ξ => aux_sym_8188 ξ I ∘L X :=
  (AuxNs3391.aux_sym_39 fun j => (aux_lem_29599 _ G).mul G.aux_sym_2758 _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (aux_decl_456 ξ (X y)).2
theorem aux_sym_4684 : AuxNs3391 G.e G.aux_sym_9180 (G.aux_sym_1508 X) fun ξ => ξ ∘L X := by
  rw [AuxNs3443.aux_sym_1508, Finset.sum_add_distrib]
  refine ((aux_sym_572 G X).add (aux_sym_3338 G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show aux_sym_8188 ξ (-I) (X y) + aux_sym_8188 ξ I (X y) = ξ (X y)
  simp only [eq_of_complex_lem_158]
  ring
theorem aux_sym_2809 : AuxNs3391 G.e G.aux_sym_9180 G.N fun ξ => -I • ξ ∘L aux_sym_5531 n := by
  rw [AuxNs3443.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((aux_sym_572 G (.id ℝ _)).add (aux_sym_3338 G (.id ℝ _)).aux_sym_191).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show aux_sym_8188 ξ (-I) y + -aux_sym_8188 ξ I y = -I * ξ (I • y)
  simp only [eq_of_complex_lem_158]
  ring
theorem aux_sym_1137 : aux_sym_8188 (-I • ξ ∘L aux_sym_5531 n) (-I) w = aux_sym_8188 ξ (-I) w ∧ aux_sym_8188 (-I • ξ ∘L aux_sym_5531 n) I w = -aux_sym_8188 ξ I w := by
  have : ∀ y, (-I • ξ ∘L aux_sym_5531 n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [eq_of_complex_lem_158, this, aux_decl_165, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem aux_eq_lem_32 : G.h = G.aux_sym_1508 (.id ℝ _) - (n : ℂ) • 1 := by
  rw [AuxNs3443.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem aux_sym_696 (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((aux_sym_2809 G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem aux_sym_2733 (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((aux_sym_2809 G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem aux_sym_1895 (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((aux_sym_4640 _ G).2 _).trans (by simp [(aux_sym_2167 _ j).1])
theorem aux_sym_1749 (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((aux_lem_29599 _ G).2 _).trans (by simp [(aux_sym_2167 _ j).2.2.2])
theorem aux_sym_9275 : aux_sym_7833 G.q (G.aux_sym_1850 w) (G.aux_sym_795 w) ∧ aux_sym_7833 G.q (G.aux_sym_795 w) (G.aux_sym_1850 w) := aux_sym_7833.aux_sym_8482 (G.aux_sym_2212 _) (G.aux_sym_2212 _)
end aux_sym_7646.aux_sym_8701.aux_sym_8878

namespace aux_sym_7646.aux_sym_8701
open aux_sym_8878
theorem aux_lem_15855 : detComplexNormDef → detNormDef → complexSumDef_33 := by
  intro aux_sym_5243 _ n V _ _ _ G
  have c : aux_sym_1921 G.e G.aux_sym_9180 := G.cyc
  have d1 := aux_sym_4684 G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (aux_sym_9322 j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((aux_sym_4640 w G).2 ξ).trans (by simp only [eq_of_complex_lem_158, neg_mul, ← sub_eq_add_neg]), (aux_lem_29599 w G).2 ξ, (aux_sym_9275 w G).1,
      (aux_sym_4640 w G).ext c (AuxNs5596.aux_sym_39 (fun j => aux_sym_4640 _ G) w) fun ξ => (aux_decl_456 ξ w).1.symm⟩, fun X => (aux_sym_4684 G X).2, fun X => (aux_sym_4684 G X).1,
    fun A X X' h => ⟨aux_sym_121 c (aux_sym_4684 G X) (aux_sym_4684 G X') (G.fld_1771 A) (G.fld_249 A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (aux_sym_2809 G).ext c ((aux_sym_4684 G _).smul _) fun _ => rfl, aux_eq_lem_32 G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨aux_sym_3262 _ (mem fun k => G.aux_sym_2758 _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), aux_sym_3262 _ (mem fun k => ((aux_lem_29599 _ G).2 _).trans (by simp [(aux_sym_2167 _ k).2.1])) (.inl (aux_lem_29599 _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((aux_sym_2809 G).aux_decl_27 (aux_sym_572 G _)).ext c ((aux_sym_572 G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((aux_sym_4684 G _).smul _).ext c (((aux_sym_572 G _).add (aux_sym_3338 G _).aux_sym_191).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, aux_sym_19 X (A y) = A (aux_sym_19 X' y) := DFunLike.congr_fun
      ((((aux_sym_5243 n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg aux_sym_19 h).trans (((aux_sym_5243 n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (aux_sym_8188 ξ s ∘L aux_sym_19 X) ∘L A = aux_sym_8188 (ξ ∘L A) s ∘L aux_sym_19 X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, eq_of_complex_lem_158, a, l (aux_sym_19 X' y)]
    exact ⟨aux_sym_121 c (aux_sym_572 G _) (aux_sym_572 G _) (G.fld_1771 A) (G.fld_249 A) fun ξ => b ξ _,
      aux_sym_121 c (aux_sym_3338 G _).aux_sym_191 (aux_sym_3338 G _).aux_sym_191 (G.fld_1771 A) (G.fld_249 A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [aux_eq_lem_32]
    exact ⟨(aux_sym_696 G j).trans (one_smul _ _).symm, aux_sym_2733 G j, (aux_sym_4640 _ G).wt c (aux_sym_2809 G) _ fun ξ => by simp [(aux_sym_1137 ξ _).1, -neg_smul],
      (aux_lem_29599 _ G).wt c (aux_sym_2809 G) _ fun ξ => by simp [(aux_sym_1137 ξ _).2, -neg_smul], aux_sym_76 ((d1.2 _).trans (one_smul _ _).symm) _, aux_sym_76 ((d1.2 _).trans (one_smul _ _).symm) _,
      aux_sym_76 ((aux_sym_4640 _ G).wt c d1 _ fun ξ => by simp) _, aux_sym_76 ((aux_lem_29599 _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine aux_sym_7833.aux_sym_39 fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (aux_sym_4629 (aux_sym_4629 (aux_sym_9322 j))) := by
      rw [show aux_sym_4629 (aux_sym_4629 (aux_sym_9322 j)) = aux_sym_9322 j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (aux_sym_1895 G j), eq_sub_of_add_eq (aux_sym_1749 G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (aux_sym_7833.mul (G.aux_sym_8398 (aux_sym_9322 j)) (aux_sym_9275 (Pi.single j 1) G).1).aux_sym_60 (aux_sym_7833.mul (G.aux_sym_8398 (aux_sym_4629 (aux_sym_9322 j))) (aux_sym_9275 (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (aux_decl_299 (aux_sym_2809 G).1 _ (mem (aux_sym_696 G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [aux_eq_lem_32]
    exact sub_eq_zero.2 ((aux_decl_299 d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [AuxNs3443.top, List.ofFn_eq_map]
    refine aux_sym_215 (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => complex_eq_lem_257 c d1 (by simp [AuxNs3443.aux_sym_1508, x, y])) (aux_sym_1895 G)
      (fun j k m => (add_comm _ _).trans (((aux_sym_4640 _ G).2 _).trans (by simp [(aux_sym_2167 _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [AuxNs3443.a', complex_eq_lem_211]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * aux_sym_8188 ξ (-I) (aux_sym_19 X (I • y)) - aux_sym_8188 (-I • ξ ∘L aux_sym_5531 n) (-I) (aux_sym_19 X y) = -2 * aux_sym_8188 ξ (-I) (aux_sym_19 X y)
    rw [aux_eq_lem_3927, map_neg, (aux_sym_664 _ _).1, (aux_sym_1137 _ _).1]
    linear_combination aux_sym_8188 ξ (-I) (aux_sym_19 X y) * I_mul_I
  · rw [AuxNs3443.complexDef_100, ← Finset.sum_neg_distrib]
    refine aux_sym_7833.aux_sym_39 fun j => ?_
    have e : G.b' j * G.e (aux_sym_4629 (aux_sym_9322 j) ∘L aux_sym_19 X) = -(G.e (aux_sym_4629 (aux_sym_9322 j) ∘L aux_sym_19 X) * G.b' j) := eq_neg_of_add_eq_zero_right (((aux_lem_29599 _ G).2 _).trans (by
      have := (aux_sym_2167 (aux_sym_19 X (Pi.single j 1)) j).2.2.1
      simp only [eq_of_complex_lem_158, ContinuousLinearMap.comp_apply, aux_eq_lem_3927, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ aux_sym_7833.mul (G.aux_sym_8398 (aux_sym_9322 j ∘L aux_sym_19 X)) (aux_sym_9275 (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (aux_sym_8188 ξ (-I) (aux_sym_19 X y) + -aux_sym_8188 ξ I (aux_sym_19 X y))
    have : I • aux_sym_19 X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, aux_decl_165, sub_eq_add_neg]
    simp only [eq_of_complex_lem_158, this, map_smul, real_smul]
    push_cast
    ring
end aux_sym_7646.aux_sym_8701

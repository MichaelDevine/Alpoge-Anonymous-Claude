import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Norm.NormLe3
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs5273
open aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxStruct26 Matrix
open aux_sym_4729 (aux_sym_3340 aux_sym_6058 AuxStruct114 aux_sym_7604)
variable {D D' E E' : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem aux_eq_lem_7708 (h : auxDef_688 e) (x y : aux_sym_3583 D.n ℚ) (x' y' : aux_sym_3583 D'.n ℚ) :
    aux_sym_297 e x x' ⬝ᵥ aux_sym_9261 E.L ℚ *ᵥ aux_sym_297 e y y' = x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ y + x' ⬝ᵥ aux_sym_9261 D'.L ℚ *ᵥ y' := by
  rw [L.trace_eq_lem_82, L.trace_eq_lem_82, L.trace_eq_lem_82, h.1, h.1, aux_eq_lem_13952, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, aux_eq_lem_5667, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem aux_decl_431 {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : auxDef_688 e) (h' : auxDef_688 e') :
    ∃ U : aux_sym_5898 E'.n, E'.Sub U ∧ E'.AuxNs313 U 2 ∧ ∀ a b c, aux_sym_297 e' a (aux_sym_297 e b c) ∈ aux_sym_4713 U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : aux_sym_5898 E'.n, ∀ a b c, aux_sym_297 e' a (aux_sym_297 e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, AuxStruct26.aux_eq_lem_9479, AuxStruct26.aux_eq_lem_11551]⟩
  have o : ∀ {α : Type} (z : aux_sym_3583 E'.n α), ∃ a b c, z = aux_sym_297 e' a (aux_sym_297 e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := aux_eq_lem_12433 (e := e') z
    obtain ⟨b, c, rfl⟩ := aux_eq_lem_12433 (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, aux_eq_lem_9546, h.1, aux_eq_lem_9546, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, aux_sym_7755 (aux_sym_297 e' a (aux_sym_297 e b c)) = aux_sym_297 e' (aux_sym_7755 a) (aux_sym_297 e (aux_sym_7755 b) (aux_sym_7755 c)) := fun a b c =>
      (aux_lem_28665 Int.cast).trans (congrArg _ (aux_lem_28665 Int.cast))
    refine ⟨aux_sym_297 e' (a + b) (aux_sym_297 e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = aux_sym_297 e' (aux_sym_7755 a - aux_sym_7755 b) (aux_sym_297 e (aux_sym_7755 b - aux_sym_7755 a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [aux_sym_7755, AuxStruct26.aux_eq_lem_9479]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [aux_sym_7755, AuxStruct26.aux_eq_lem_9479, AuxStruct26.aux_eq_lem_11551] <;> ring, aux_eq_lem_7708 h', aux_eq_lem_7708 h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.aux_lem_33201, aux_lem_28665, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem aux_lem_8853 {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + 0 ∈ D'.X) :
    aux_sym_3340 D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]
theorem aux_lem_1590 {R : ℕ} (b : aux_sym_6058 R) (p : Prop) [Decidable p] : aux_sym_4729.aux_sym_1701 R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using aux_sym_4729.AuxNs924.aux_lem_17504 (K := ℚ) (c := 1) (by simpa using this) this, aux_sym_4729.AuxNs924.aux_sym_738 this]
theorem aux_sym_5071 (y : aux_sym_3583 D.n ℝ) : aux_sym_4062 (1 : aux_sym_5046 D.n ℚ) *ᵥ y + 0 = y := by simp [aux_sym_4062]
theorem matrix_eq_lem_103 (h : auxDef_688 e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, aux_sym_3340 E D' α 0 ∧ (∀ R, aux_sym_6058 R → aux_sym_4729.AuxNs4330 R α) ∧
    ∀ x x', aux_sym_4062 α *ᵥ aux_sym_297 e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ aux_sym_297 e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, AuxStruct26.aux_eq_lem_11551]
  have k' : ∀ x x', aux_sym_4062 α *ᵥ aux_sym_297 e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, aux_sym_4062, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), AuxStruct26.aux_eq_lem_11551]
  refine ⟨α, aux_lem_8853 (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ aux_lem_1590 b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 (e := e) x
    obtain ⟨z, z', rfl⟩ := aux_eq_lem_12433 (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, aux_eq_lem_9546, k, k, k]
  · obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open aux_sym_4729.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem complex_prod_eq_of_card_lem (n1 : Fintype.card κ ≤ R) (aux_sym_6544 : Fintype.card ι ≤ R) (aux_sym_1186 : Fintype.card a ≤ R) (aux_sym_9071 : Fintype.card c ≤ R) (aux_sym_9878 : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : aux_sym_7604 R H) (k : aux_sym_7604 R G) (k' : aux_sym_7604 R G') : aux_sym_7604 (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := aux_sym_1728.aux_sym_6872 AuxNs366.aux_lem_10622 g b
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card ι) 0 := ⟨aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card a) 0 := ⟨aux_sym_1186⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card c) 0 := ⟨aux_sym_9071⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card d) 0 := ⟨aux_sym_9878⟩
  have : ∀ i k, aux_sym_2733 (aux_sym_6872 g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) h).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) k).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) k').comp
  exact aux_sym_10488 (aux_sym_6872 g b) 40
theorem exists_of_complex_card_lem (n1 : Fintype.card κ ≤ R) (aux_sym_9071 : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : aux_sym_7604 R G) :
    aux_sym_7604 (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := aux_sym_1728.aux_sym_6872 AuxNs366.aux_lem_10622 g b
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card c) 0 := ⟨aux_sym_9071⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) k).comp
  exact aux_sym_10488 (aux_sym_6872 g b) 9
end AuxNs5875.AuxNs5273

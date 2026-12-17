import Proofs.WittVector.WittMatrixDet18

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def matrixZmodDef_28 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a b,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def matrixZmodNnrealDef_3 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p))
    (t : ℝ≥0) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (t • a) = t • ξ Z w a

def matrixZmodSumDef (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a b, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    aux_sym_6129 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y

def matrixZmodDef_26 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) (i : τ ↪ σ) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def AuxNs4004 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → AuxNs285 (ξ Z w a)

def zmodDef_271 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a
    (u : σ → AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def AuxNs4626 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a (α γ : σ) (i : ℕ) (χ : AuxNs265 p), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) →
        AuxNs564 w →
    (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : AuxNs265 p) ^ i * χ) • w γ)) a = ξ Z w a

def matrixZmodDistDef_4 (ξ : matrixZmodNnrealDef_2 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n))
      (v : Matrix Unit A (AuxNs265 p)) (j : Fin n),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → AuxNs564 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω)

def aux_sym_9448 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : aux_sym_1256.aux_sym_7932 p) :
    Matrix Unit (A ⊕ B) (AuxNs265 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : AuxNs265 p) ^ c * WittVector.teichmuller p t else 0

def AuxNs3684 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (AuxNs265 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → aux_sym_1797 → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (AuxNs265 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), AuxNs2909 (fun ω α => Z α ω) →
        (∀ i, AuxNs564 (L i)) →
    ∃ E : B → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ) (hΨ : aux_sym_3844.AuxNs2400 Ψ),
        (∀ y, aux_sym_2222 hΦ (aux_sym_2222 hΨ y) = y) ∧ ∀ i,
            aux_sym_7087 (aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

def AuxNs6430 : Prop := primeDef_21 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  AuxNs3684 ξ (1 : Matrix B B (AuxNs265 _)) ∧ ∀ g h : Matrix B B (AuxNs265 _), AuxNs3684 ξ g → AuxNs3684 ξ h →
      AuxNs3684 ξ (g * h)

def AuxNs3820 : Prop := primeDef_21 fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (AuxNs265 p)), (∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) → AuxNs3684 ξ g → AuxNs3684 ξ h

def matrixDef_214 : Prop := primeDef_21 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → AuxNs3684 ξ (Matrix.transvection a b (c : AuxNs265 p))

def AuxNs1313 : Prop := primeDef_21 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (aux_sym_1256.aux_sym_7932 p)ˣ), AuxNs3684 ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))))

def AuxNs2820 : Prop := AuxNs3316 → primeDef_21 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (AuxNs265 p)), g.det = 1 → AuxNs3684 ξ g) →
      matrixZmodNnrealDef_4 ξ

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

def auxDef_5487 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → matrixZmodDef_28 ξ ∧ matrixZmodNnrealDef_3 ξ

def AuxNs3135 : Prop := AuxNs3848 → primeDef_21 fun _ ξ κ => matrixZmodNnrealDef_4 ξ → matrixZmodSumDef ξ κ

def AuxNs6850 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → matrixZmodDef_26 ξ

def AuxNs4754 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → AuxNs4004 ξ

def AuxNs5594 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (AuxNs265 p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)),
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z (M * w) a = ξ Z w a

def AuxNs5140 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a
      (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ),
    AuxNs2909 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)) a = ζ E a

def matrixZmodDef_32 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (u : σ → AuxNs265 p),
    AuxNs2909 (fun ω α => E α ω) → (∀ α, (p : AuxNs265 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def AuxNs3209 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5140 → matrixZmodDef_32 →
  primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → zmodDef_271 ξ

def AuxNs5759 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
    zmodDef_271 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : AuxNs265 p), α ≠ γ →
    AuxNs2909 (fun ω α => E α ω) → (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (AuxNs265 p)).updateRow α (Pi.single α (1 : AuxNs265 p) + ((p : AuxNs265 p) ^ i * χ) •
        (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p))) a = ζ E a

def AuxNs3212 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5759 → primeDef_21 fun _ ξ _ =>
    matrixZmodNnrealDef_4 ξ → zmodDef_271 ξ →
  AuxNs4626 ξ

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_5167.aux_sym_10058

theorem aux_lem_1002 (mul : AuxNs6430) (congr : AuxNs3820) (aux_sym_5955 : matrixDef_214)
    (sc : AuxNs1313)
    (fin : AuxNs2820) : auxDef_13376 := by
  intro aux_sym_4681 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (aux_sym_4681 p n B (fun g => AuxNs3684 ξ g) (fun a b c hab => aux_sym_5955 p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem aux_lem_7338 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (normal : AuxNs4754)
    (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (one : matrixZmodDef_32) (unit : AuxNs3209) (h_step_33757 : AuxNs5759)
    (aux_sym_4519 : AuxNs3212) :
    auxDef_7281 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : zmodDef_271 ξ := unit lim h_step_36330 aux_sym_8355 one p W n ζ ξ κ hn hp ex rule tr
  have as : matrixZmodDef_28 ξ ∧ matrixZmodNnrealDef_3 ξ := h_step_6512 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.aux_sym_2144, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    aux_sym_4519 lim h_step_36330 h_step_33757 p W n ζ ξ κ hn hp ex rule tr u⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs6430

variable {p : ℕ} [Fact p.Prime] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

theorem of_matrix_lem_45 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (AuxNs265 p)}
    {g : Matrix B B (AuxNs265 p)}
    (hL : AuxNs564 L) (hg : IsUnit g.det) : AuxNs564 (L * g) := by
  set r : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold AuxNs564
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem aux_eq_lem_13176 (x : W.M.F) : aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 W.M) x = x := aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_1363 {φ ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) (hψ : aux_sym_3844.AuxNs2400 ψ)
    (x : W.M.F) :
    aux_sym_2222 (hφ.comp hψ) x = aux_sym_2222 hψ (aux_sym_2222 hφ x) := aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_32427 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : aux_sym_7087 x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem aux_lem_17280 {x y z : W.M.F} {c c' : ℝ} (h : aux_sym_7087 x y c) (h' : aux_sym_7087 y z c') :
    aux_sym_7087 x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem aux_lem_6731 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B] :
    AuxNs3684 ξ (1 : Matrix B B (AuxNs265 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a aux_sym_5944 _ => ⟨Z, aux_sym_5944, fun ε hε => ?_⟩⟩
  refine ⟨AuxStruct26.Hom.aux_decl_6 _, AuxStruct26.Hom.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 W.M, aux_sym_3844.AuxNs2400.aux_decl_6 W.M,
      fun y => by rw [aux_eq_lem_13176, aux_eq_lem_13176],
    fun i => ?_⟩
  rw [aux_eq_lem_13176, Matrix.mul_one]
  exact aux_lem_32427 _ hε.le

theorem aux_lem_17816 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (AuxNs265 p)}
    (hg : AuxNs3684 ξ g) (hh : AuxNs3684 ξ h) : AuxNs3684 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a aux_sym_5944 hL => ?_⟩
  obtain ⟨h_step_41180, h_step_29080, aux_sym_10014⟩ := hh.2 Z (fun i => L i * g) a aux_sym_5944 (fun i => of_matrix_lem_45 (hL i) hg.1)
  obtain ⟨aux_sym_4126, h_step_6029, aux_sym_6568⟩ := hg.2 h_step_41180 L a h_step_29080 hL
  refine ⟨aux_sym_4126, h_step_6029, fun ε hε => ?_⟩
  obtain ⟨h_step_1404, h_step_42137, h_step_18659, h_step_5944, h_step_29499, h_step_42912⟩ := aux_sym_10014 (ε / 2) (half_pos hε)
  obtain ⟨h_step_8258, h_step_21384, h_step_27119, h_step_44388, h_step_17951, h_step_36685⟩ := aux_sym_6568 (ε / 2) (half_pos hε)
  refine ⟨h_step_1404.comp h_step_8258, h_step_21384.comp h_step_42137, h_step_27119.comp h_step_18659, h_step_5944.comp h_step_44388, fun y => ?_, fun i => ?_⟩
  · rw [aux_lem_1363 h_step_5944 h_step_44388, aux_lem_1363 h_step_27119 h_step_18659, h_step_17951, h_step_29499]
  · have step := aux_lem_17280 ((AuxNs4096.aux_iff_lem_240 h_step_18659).2 (h_step_36685 i)) (h_step_42912 i)
    rw [add_halves, ← aux_lem_1363 h_step_27119 h_step_18659, Matrix.mul_assoc] at step
    exact step

end AuxNs6430

theorem aux_lem_28623 : AuxNs6430 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨AuxNs6430.aux_lem_6731 ξ, fun _ _ hg hh => AuxNs6430.aux_lem_17816 ξ hg hh⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs3820

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_20 {n : ℕ} (hn : 0 < n) {x y : AuxNs265 p}
    (hxy : (p : AuxNs265 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : AuxNs265 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_eq_of_matrix_lem_3 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (AuxNs265 p)}
    (hgh : ∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => witt_eq_lem_20 hn (hgh a b)

theorem det_eq_lem_57 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (AuxNs265 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem of_matrix_lem_45 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (AuxNs265 p)}
    {g : Matrix B B (AuxNs265 p)}
    (hL : AuxNs564 L) (hg : IsUnit g.det) : AuxNs564 (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← det_eq_lem_57]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold AuxNs564
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem of_matrix_lem_226 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (AuxNs265 p))
    {g h : Matrix B B (AuxNs265 p)}
    (hgh : ∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : AuxNs265 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end AuxNs3820

open AuxNs3820 in
theorem aux_lem_8515 : AuxNs3820 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨aux_sym_6395, aux_sym_4717⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a aux_sym_5944 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, det_eq_lem_57, ← witt_eq_of_matrix_lem_3 hn hgh,
        ← det_eq_lem_57]
    exact (aux_sym_6395.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_step_42453⟩ := aux_sym_4717 Z L a aux_sym_5944 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_step_31441⟩ := h_step_42453 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) aux_sym_5944 (of_matrix_lem_45 (hL i) aux_sym_6395)
        (of_matrix_lem_226 (L i) hgh)
    have hi : aux_sym_7087 (aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_step_31441 i
    rw [hc] at hi
    exact hi

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_5167.aux_sym_10058

private theorem matrix_eq_lem_310 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def matrixDef_243 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem aux_lem_12581 : matrixDef_214 := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x aux_sym_5944 hL
  have hE : AuxNs2909 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => matrixDef_243 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrix_eq_lem_310]
      rfl
    rw [key]
    exact aux_sym_1069.aux_lem_17925 aux_sym_5944 _
  have aux_sym_8526 : ∀ y, AuxNs4096.aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨AuxStruct26.Hom.aux_decl_6 _, AuxStruct26.Hom.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 _,
    fun y => by rw [aux_sym_8526, aux_sym_8526], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) aux_sym_5944 hE (hL i)
  rw [matrix_eq_lem_310] at hp
  rw [aux_sym_8526]
  convert AuxNs4096.aux_sym_7087.aux_sym_169 (ξ Z (L i * Matrix.transvection a b (c : AuxNs265 p)) (x i)) hε.le using 2

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

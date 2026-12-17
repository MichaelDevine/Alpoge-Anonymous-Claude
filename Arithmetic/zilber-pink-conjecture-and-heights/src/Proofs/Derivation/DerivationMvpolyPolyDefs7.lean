import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.Matrix.MatrixDetComplexDefs2
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly138
import Proofs.Derivation.DerivationMvpolyPolyIff3
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.J
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_7961
structure aux_sym_6119 (U : Type) (n N : ℕ) where
  aux_sym_8270 : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  aux_sym_10214 : Fin n → Fin N → U
  h : ∀ l r, aux_sym_8270 l (β r) (aux_sym_10214 l r)
abbrev AuxNs231 (n : ℕ) := Bool ⊕ Fin n
abbrev aux_sym_3063 (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : aux_sym_6119 U n N)
def AuxNs5032 (w : AuxNs231 n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.aux_sym_8270 i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.aux_sym_10214 l) id
def AuxNs4661 (w : AuxNs231 n → Matrix U (Fin N) A) (k : aux_sym_3063 U n → A) := AuxNs5032 I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def aux_decl_10 (π : A →+* A) (d : Fin n → Derivation ℤ A A) : AuxNs231 n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def aux_sym_4128 (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : aux_sym_3063 U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : AuxNs231 n → Matrix U (Fin N) A} {k : aux_sym_3063 U n → A} {Γ : Fin n → aux_sym_5046 N A} {e : aux_sym_5046 N A} (φ : A →+* A')
theorem AuxNs4661.map (h : AuxNs4661 I w k Γ e) : AuxNs4661 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem AuxNs4661.aux_lem_51 (f : Function.Injective φ) (h : AuxNs4661 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    AuxNs4661 I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem AuxNs4661.aux_sym_9676 (h : AuxNs4661 I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.aux_sym_10214 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : aux_sym_5046 N A} {Y : aux_sym_5046 N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem aux_decl_44 (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, AuxNs4661 I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, AuxNs4661 I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.aux_sym_10214 i) id - (w (.inr i)).submatrix I.β id)
    ((h.aux_sym_9676 i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.aux_lem_51 φ f⟩

theorem aux_sym_3558 {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem aux_decl_513 {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : aux_sym_5046 m A}
    (aux_sym_10603 : j * V = ρ) (aux_sym_3482 : V * W = 1) (a : ∀ i u u', I.aux_sym_8270 i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.aux_sym_10214 l r)) :
    ∃ Γ e, AuxNs4661 I (fun o => j.map (aux_decl_10 π d o)) (aux_sym_4128 d κ t) Γ e := by
  have aux_sym_3055 : ρ * W = j := by rw [← aux_sym_10603, Matrix.mul_assoc, aux_sym_3482, Matrix.mul_one]
  have aux_sym_2416 : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← aux_sym_10603, aux_sym_3558, Matrix.add_mul, Matrix.mul_assoc, aux_sym_3482, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have aux_sym_9490 : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, aux_sym_3055]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (aux_sym_2416 i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun aux_sym_3055 u'))
  · change j.map π * _ = κ * j
    rw [aux_sym_9490, ← b, ← aux_sym_10603, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [aux_sym_9490, ← aux_sym_3055]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.aux_sym_10214 l) id
    rw [aux_sym_2416, aux_sym_9490, ← aux_sym_3055, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← aux_sym_3558]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : AuxNs4661 I (fun o => j.map (aux_decl_10 π d o)) (aux_sym_4128 d κ t) Γ e) {Z : aux_sym_5046 N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.aux_sym_10214 l) id - (j.submatrix I.β id).map (d l) := h.aux_sym_9676
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.aux_sym_10214 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [aux_sym_3558, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [aux_sym_3558, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : aux_sym_6279 A N n} (ok : P.AuxNs149)
include ok
theorem aux_sym_2646 (i : Fin n) (r : aux_sym_3583 N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (aux_sym_3558 (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* aux_decl_296 P.c ((P.Γ i)ᵀ j) := by
    rw [aux_decl_296, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.aux_sym_1508 i j), vecMul_add, vecMul_add]
  abel
theorem aux_decl_272 [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : aux_decl_296 P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [aux_decl_296, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.aux_sym_8744.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (aux_sym_3558 (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.aux_sym_1211 i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (aux_sym_2733 aux_sym_8737 aux_sym_360 aux_sym_3623 aux_sym_7622 aux_sym_6047 aux_sym_3981 aux_sym_10768 aux_sym_6872 Sc aux_sym_10488 aux_sym_5)
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
open M (aux_sym_6799 aux_sym_67 AuxStruct27 aux_sym_5458 AuxNs367)
structure aux_sym_10496 (F : ℕ → ℕ) : Prop where
  g : AuxStruct114 F
  aux_sym_3597 : K.auxDef_12621
  wi : K.auxDef_5996
  aux_sym_6612 : K.complexDef_149
  r1 : M.complexDef_498 F
  aux_sym_3555 : auxDef_2796 F
  aux_sym_4070 : complexCardDef_7 F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℂ γ] [Fintype σ] {a : α} {x : β}
theorem complex_lem_202 (h : aux_sym_9152 ℂ R a x) (l : R ≤ R') : aux_sym_9152 ℂ R' a x := fun j => (h j).imp fun _ k => ⟨AuxNs924.aux_sym_2248 k.1 l, k.2⟩
theorem complex_lem_97 {y : σ → β} : aux_sym_9152 ℂ R a y ↔ ∀ i, aux_sym_9152 ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem complex_lem_215 {y : γ} (h : aux_sym_9152 ℂ R a x) (h' : aux_sym_9152 ℂ R a y) : aux_sym_9152 ℂ R a (x, y) := Sum.rec h h'
theorem complex_lem_68 {c : γ} (h : aux_sym_9152 ℂ R x c) : aux_sym_9152 ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, AuxNs924.of_mvpoly_lem_49 (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : aux_sym_10496 F) (b : aux_sym_6058 R) {f : β → γ} (i : ℕ) (hf : aux_sym_6047 auxDef_12410 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 i)) f 30)
theorem aux_sym_624 (j : ℕ) (l : j ≤ 36 := by omega) : A j ((aux_sym_6872 H.g b).aux_sym_326 i) ≤ (aux_sym_6872 H.g b).aux_sym_326 (i + 4) :=
  (K.aux_sym_4136 H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem complex_lem_85 (x : β) : aux_sym_9152 ℂ (A 32 ((aux_sym_6872 H.g b).aux_sym_326 i)) x (f x) :=
  ((H.wi β γ _ ((aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 i)).aux_sym_8675 30) (aux_sym_2733.aux_sym_73 hf.g.c).le (aux_sym_2733.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem aux_decl_224 (c : aux_decl_368 ℂ α ≤ R) (h : aux_sym_9152 ℂ ((aux_sym_6872 H.g b).aux_sym_326 i) a x) : aux_sym_9152 ℂ ((aux_sym_6872 H.g b).aux_sym_326 (i + 5)) a (f x) := fun j =>
  complex_lem_202 (H.r1 α β _ ((aux_sym_6872 H.g b).aux_sym_8675 (i + 4)) (c.trans ((aux_sym_6872 H.g b).up (i := 0))) ((aux_sym_2733.aux_sym_73 hf.g.c).le.trans (aux_sym_624 H b i 30)) a x _
    (complex_lem_202 h (aux_sym_6872 H.g b).up) (complex_lem_68 fun _ => complex_lem_202 (complex_lem_85 H b i hf x) (aux_sym_624 H b i 32) j)) ((aux_sym_6872 H.g b).aux_decl_289 _).ge ()
theorem aux_lem_27691 (h : auxDef_6426 ℂ ((aux_sym_6872 H.g b).aux_sym_326 i) x) : auxDef_6426 ℂ ((aux_sym_6872 H.g b).aux_sym_326 (i + 4)) (f x) := fun j =>
  AuxNs924.aux_sym_8505 (H.aux_sym_6612.1 β γ _ ((aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 i)).aux_sym_8675 32) ((aux_sym_2733.aux_sym_73 hf.g.c).le.trans (AuxNs924.aux_lem_29977 (by omega) _))
    ((aux_sym_2733.r hf.g.c).le.trans (AuxNs924.aux_lem_29977 (by omega) _)) x _ (fun j => AuxNs924.aux_sym_8505 (h j) (AuxNs924.aux_le_lem_2368 32 _)) (complex_lem_85 H b i hf x) j)
    (aux_sym_624 H b i 33)
end

section
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {n R R' : ℕ} (a : AuxStruct245 m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.aux_lem_13039 h.2.2.2.2.2 l⟩
theorem complex_eq_lem_689 {f : T.R} (h : aux_sym_5458 m R f) : ∃ p : (m.κ → ℂ) → ℂ, aux_sym_7951 ℂ R p ∧ ∀ x, T.ev x f = p (aux_sym_6799 m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap aux_sym_4014 ℂ) P),
    AuxNs924.of_mvpoly_lem_49 (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap aux_sym_4014 ℂ) y P)).symm⟩, fun x => mvpoly_aeval_eq_lem_43 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.aux_sym_2284 _ (p.2 μ)
theorem aux_lem_16543 : T.aux_sym_235 (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact aux_lem_16024 (j := 1) (AuxNs64.P.aux_lem_23440 a.I) (m.aux_sym_7014 _)
theorem aux_lem_16066 (h : AuxStruct27 ξ) (hx : a.AuxStruct101 x) (g : T.G) : a.AuxStruct101 (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← aux_eq_lem_3396, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem aux_sym_2845 (q : aux_sym_4014) : Val B x (ringHomAlgHomDef_26 T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, mem_of_subgroup_lem_17, alg_hom_lem_197 q, aux_lem_15338,
  by simp, by rw [map_one, mul_one, alg_hom_eq_lem_115], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem sum_lem_4 (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) aux_lem_4636 fun i _ _ => of_complex_lem_29 (h i)
theorem sum_eq_of_ring_hom_lem_5 [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : aux_sym_5800 g π) (o : AuxNs231 n) (c : ι → aux_sym_4014) (f : ι → T.F) :
    aux_decl_10 π a.d o (∑ i, ringHomAlgHomDef_26 T (c i) * f i) = ∑ i, ringHomAlgHomDef_26 T (c i) * aux_decl_10 π a.d o (f i) := by
  have e : ∀ q, π (ringHomAlgHomDef_26 T q) = ringHomAlgHomDef_26 T q := fun q => T.φ.injective (by
    rw [p, alg_hom_eq_lem_115, P.aux_eq_lem_9955]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [aux_decl_10, map_sum, map_mul, e], by
    simp only [aux_decl_10, map_sum, Derivation.leibniz, eq_zero_of_derivation_ring_hom_lem_2, mul_zero, add_zero, smul_eq_mul]]
abbrev aux_sym_87 (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def aux_sym_192 {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : aux_sym_87 κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem sum_eq_of_complex_lem_86 (hx : a.AuxStruct101 x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (aux_sym_6799 m x)) :
    ∃ φ : aux_sym_87 m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.AuxStruct101 x → ∀ μ, Val m.Γ x (φ μ) (aux_sym_192 R _ (a.I 0) p (aux_sym_6799 m x) μ)) ∧
      ∀ f, aux_sym_9773 R m a (fun _ => True) f → ∃ c : _ → aux_sym_4014, f = ∑ μ, ringHomAlgHomDef_26 T (c μ) * φ μ := by
  have dg : ∀ μ : aux_sym_87 m.κ R (T.k * (T.n + 1) + 2), T.aux_sym_235 ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, complex_iff_lem_18.1 (m.aux_sym_7014 _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.aux_sym_1453 _).2 ⟨_, _, _, dg μ, aux_lem_6890 (aux_lem_16543 a) μ.1.1.1, rfl⟩
  have aux_sym_6643 : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (aux_sym_10928 hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.aux_sym_35 m.Γ) (fun _ _ => mem_of_subgroup_lem_9) mem_of_subgroup_lem_17 fun j _ => mem_of_subgroup_lem (P.aux_sym_961 j) _, _,
      mem_of_subgroup_lem (mem_of_subgroup_lem_9 (P.aux_sym_961 _) (m.aux_sym_4195 _)) _, dg μ, aux_lem_6890 (aux_lem_16543 a) _, e, by rw [hφ, div_mul_cancel₀ _ (aux_sym_6643 _)],
      (eq_div_iff e).1 ?_⟩
    simp only [aux_sym_192, map_prod, map_pow, map_mul, hp, aux_sym_6799]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ aux_sym_4014, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full _).1 fx)
    have := finset_eq_zero_of_sum_lem_2 d (fun i => mvpoly_aeval_lem_3 m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (aux_sym_87 m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : aux_sym_87 m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => ringHomAlgHomDef_26 T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (aux_sym_6643 e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, alg_hom_eq_lem_115, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.aux_sym_5171 auxDef_12410 s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [aux_sym_2733 s (Fintype.card κ) 0] [aux_sym_2733 s (Fintype.card U) 0] [aux_sym_2733 s (Fintype.card V) 0] [aux_sym_2733 s (Fintype.card M) 0] [aux_sym_2733 s n 0] [aux_sym_2733 s N 0]
theorem aux_sym_9588 {α β : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] {f : α → β} {j : ℕ} [h : aux_sym_3981 auxDef_12410 s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    aux_sym_6047 auxDef_12410 s f 30 :=
  have := aux_sym_2733.r h.p.g.c
  have := aux_sym_2733.aux_sym_73 (aux_sym_2733.aux_sym_73 h.p.g.c).le
  have i : aux_sym_360 ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : aux_sym_3623 ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem aux_lem_27895 [aux_sym_2733 s R 0] [aux_sym_2733 s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : aux_sym_7951 ℂ R p) : aux_sym_6047 auxDef_12410 s (aux_sym_192 R d i p) 30 := by
  have := (aux_sym_360.aux_decl_157 (s := s) h).comp
  unfold aux_sym_192
  exact aux_sym_9588 s
theorem complex_lem_19 (c : U → V → M → ℂ) [aux_sym_8737 ℂ s c 0] : aux_sym_6047 auxDef_12410 s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := aux_sym_9588 s
theorem complex_of_matrix_lem_46 {C : Matrix U V ℂ → Prop} {Q : (AuxNs231 n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((AuxNs231 n × M) ⊕ κ → ℂ) → Prop}
    (c : aux_sym_7604 (s.aux_sym_326 0) C) (q : aux_sym_7604 (s.aux_sym_326 0) Q) (h : aux_sym_7604 (s.aux_sym_326 0) S) : aux_sym_7622 auxDef_12410 s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (aux_sym_7622.aux_decl_157 (s := s) c).comp
  have := (aux_sym_7622.aux_decl_157 (s := s) q).comp
  have := (aux_sym_7622.aux_decl_157 (s := s) h).comp
  exact aux_sym_7622.up inferInstance (by decide)
variable (I : aux_sym_6119 U n N)
def aux_sym_2428 (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (AuxNs231 n → Matrix U (Fin N) ℂ) × (aux_sym_3063 U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, AuxNs4661 I p.1 p.2 Γ e
theorem aux_lem_13191 : aux_sym_7604 (s.aux_sym_326 30) (aux_sym_2428 I) := by
  unfold aux_sym_2428
  exact K.aux_lem_13881 s 30
theorem aux_lem_5449 : aux_sym_7604 (s.aux_sym_326 36) (Qq I) := by
  have : aux_sym_7622 auxDef_12410 s (fun _ (p : (AuxNs231 n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, AuxNs5032 I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold AuxNs5032
    exact aux_sym_7622.up inferInstance (by decide)
  have : aux_sym_7622 auxDef_12410 s (fun _ (p : (AuxNs231 n → Matrix U (Fin N) ℂ) × (aux_sym_3063 U n → ℂ)) => ∃ Γ e, AuxNs4661 I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (AuxNs231 n → Matrix U (Fin N) ℂ) × (aux_sym_3063 U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact aux_sym_10488 s 36
theorem matrix_complex_lem_11 : aux_sym_6047 auxDef_12410 s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := aux_sym_9588 s
theorem matrix_complex_lem_12 (p q : Fin n → U) : aux_sym_6047 auxDef_12410 s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := aux_sym_9588 s
theorem complex_lem_216 : aux_sym_6047 auxDef_12410 s (fun p : aux_sym_5046 N ℂ × aux_sym_5046 N ℂ × aux_sym_5046 N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := aux_sym_9588 s
theorem trace_complex_lem : aux_sym_6047 auxDef_12410 s (fun c : Fin N → aux_sym_5046 N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := aux_sym_9588 s
theorem matrix_complex_lem_23 (u v : U) (i : κ) [aux_sym_2733 s R 0] [aux_sym_2733 s d 0] {q : (κ → ℂ) → ℂ} (h : aux_sym_7951 ℂ R q) :
    aux_sym_6047 auxDef_12410 s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × aux_sym_5046 N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (aux_sym_360.aux_decl_157 (s := s) h).comp
  exact aux_sym_9588 s
theorem complex_lem_22 (p : Fin n → κ) (i : κ) : aux_sym_6047 auxDef_12410 s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := aux_sym_9588 s
end

section
variable {F : ℕ → ℕ} (H : aux_sym_10496 F) {T : aux_sym_6157} {m : T.aux_sym_6412} {n N R : ℕ} (a : AuxStruct245 m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem complex_le_of_card_lem_4 (h : Fintype.card κ ≤ R) : aux_decl_368 ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem aux_decl_457 (b : aux_sym_6058 R) {k : ℕ} (h : k ≤ R) (i : ℕ) : aux_sym_2733 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 i)) k 0 := ⟨h.trans ((aux_sym_6872 H.g b).up (Nat.zero_le i))⟩
theorem aux_decl_242 (b : aux_sym_6058 R) (k i : ℕ) {j : ℕ} [aux_sym_2733 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 0)) k j] (l : j ≤ 9 := by decide) :
    aux_sym_2733 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 (i + 1))) k 0 := ⟨((aux_sym_5 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 0)) k 9 l).trans (H.g.le R)).trans ((aux_sym_6872 H.g b).up (Nat.le_add_left 1 i))⟩
theorem aux_sym_2124 {B : Subgroup T.G} (c : κ → aux_sym_4014) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, ringHomAlgHomDef_26 T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := sum_lem_4 _ fun i => of_complex_lem_104 (aux_sym_2845 _) (h i)
include H in
open Classical in
theorem spec (h0 : aux_sym_67 m R) (gp : aux_sym_11009 ξ ε) (hx : a.AuxStruct101 x) (pb : aux_sym_5800 g π) (aux_sym_2167 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : aux_sym_7951 ℂ R p) (h_step_39042 : ∀ x, T.ev x (m.J a.I) = p (aux_sym_6799 m x)) (aux_sym_10903 : auxDef_6426 ℂ R (aux_sym_6799 m x))
    (r1 : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (aux_sym_6799 m ξ)) (aux_sym_5923 : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (aux_sym_6799 m (g • ξ))) (h_step_24890 : Fintype.card U ≤ R) (aux_sym_3048 : Fintype.card V ≤ R)
    (h_step_21435 : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (aux_sym_7136 : ∀ u v, aux_sym_9773 R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (AuxNs231 n → Matrix U V ℂ) × (κ → ℂ) → Prop} (aux_sym_9486 : aux_sym_7604 R C) (aux_sym_10281 : aux_sym_7604 R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : AuxNs231 n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (aux_decl_10 π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (aux_decl_10 π a.d o)).map ε, ε ∘ k) ∧ aux_sym_9152 ℂ (F^[17] R) (aux_sym_6799 m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (aux_sym_6872 H.g b).up (Nat.zero_le i)
  have := fun i => H.aux_sym_3597.aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 i)
  have := aux_decl_457 H b h0.2.1
  have := aux_decl_457 H b h0.2.2.2.1
  have := aux_decl_457 H b h0.2.2.2.2.1
  have := aux_decl_457 H b (a.hn.trans_le h0.2.2.2.1)
  have := aux_decl_457 H b le_rfl
  have := aux_decl_457 H b h_step_24890
  have := aux_decl_457 H b aux_sym_3048
  have := aux_decl_457 H b h_step_21435
  have aux_sym_9297 := fun i => aux_decl_242 H b (Fintype.card (aux_sym_87 m.κ R (T.k * (T.n + 1) + 2))) i
  have aux_sym_4243 := have := aux_decl_242 H b (T.k * (T.n + 1) + 2) 0; aux_lem_27895 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := sum_eq_of_complex_lem_86 a hx R h_step_39042
  choose c hc using fun u i => v2 _ (aux_sym_7136 u i)
  have h_step_48284 : a.AuxStruct101 ξ := one_smul T.G ξ ▸ aux_lem_16066 a gp.1 hx 1
  have aux_sym_1323 := aux_decl_224 H b 1 aux_sym_4243 (complex_le_of_card_lem_4 h0.2.1) (complex_lem_202 r1 (u0 _))
  have aux_sym_1492 := aux_decl_224 H b 1 aux_sym_4243 (complex_le_of_card_lem_4 h0.2.1) (complex_lem_202 aux_sym_5923 (u0 _))
  have aux_sym_3354 := aux_lem_27691 H b 1 aux_sym_4243 fun j => AuxNs924.aux_sym_8505 (aux_sym_10903 j) (u0 _)
  rw [← funext fun μ => eq_of_complex_lem_459 (gp.2 _) (P.aux_lem_360 (v1 ξ h_step_48284 μ))] at aux_sym_1323
  rw [← funext fun μ => eq_of_complex_lem_459 (gp.2 _) ((aux_sym_2167 _ _ _).2 (P.aux_lem_360 (v1 _ (aux_lem_16066 a gp.1 hx g) μ)))] at aux_sym_1492
  generalize aux_sym_192 R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, aux_sym_8429, h_step_6009, aux_sym_8367⟩ := H.aux_sym_4070 T m _ (aux_lem_8788 h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : AuxNs231 n × _ => aux_decl_10 π a.d o.1 (φ o.2)) k)
    (((aux_sym_5 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 (0 + 1))) _ 9).trans (aux_sym_624 H b 1 9)).trans (aux_sym_6872 H.g b).up) (complex_lem_97.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [complex_lem_202 (complex_lem_97.1 aux_sym_1323 μ) (aux_sym_6872 H.g b).up, complex_lem_202 (complex_lem_97.1 aux_sym_1492 μ) (aux_sym_6872 H.g b).up, complex_lem_202 (H.aux_sym_3555 T m _ (aux_lem_8788 h0 (u0 _)) ξ ε gp n a i _ h_step_48284
        (complex_lem_97.1 aux_sym_1323 μ)) ((aux_sym_6872 H.g b).aux_decl_289 6).ge, complex_lem_202 (complex_lem_97.1 rk i) (u0 _)]))
  have D := complex_of_matrix_lem_46 (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 (7 + 1))) (K.P.aux_lem_13039 aux_sym_9486 (u0 _)) (K.P.aux_lem_13039 aux_sym_10281 (u0 _)) (K.P.aux_lem_13039 aux_sym_8429 ((aux_sym_6872 H.g b).aux_decl_289 7).ge)
  obtain ⟨y, ⟨aux_sym_2778, y2⟩, ry⟩ := (H.wi _ _ _ ((aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 8)).aux_sym_8675 30) (aux_sym_2733.aux_sym_73 D.c).le (aux_sym_2733.r D.c).le _ D.h () (mv (aux_sym_6799 m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ aux_sym_2124 _ fun μ => P.aux_lem_360 (v1 x hx μ), fun v aux_sym_6589 => by
      obtain ⟨x', h⟩ := aux_sym_8367 v aux_sym_6589
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, sum_eq_of_ring_hom_lem_5 a pb]
      exact aux_sym_2124 _ fun μ => h (.inl (o, μ))⟩).1
  have ay : auxDef_6426 ℂ ((aux_sym_6872 H.g b).aux_sym_326 (8 + 4)) y := fun j => AuxNs924.aux_sym_8505 (H.aux_sym_6612.1 _ _ _ ((aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 8)).aux_sym_8675 32)
    ((aux_sym_2733.aux_sym_73 D.c).le.trans (AuxNs924.aux_lem_29977 (by omega) _)) ((aux_sym_2733.r D.c).le.trans (AuxNs924.aux_lem_29977 (by omega) _)) _ y
    (fun j => AuxNs924.aux_sym_8505 (aux_sym_3354 j) (((aux_sym_6872 H.g b).up (j := 8)).trans (AuxNs924.aux_le_lem_2368 32 _))) ry j) (aux_sym_624 H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → aux_sym_4014, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, ringHomAlgHomDef_26 T (c' u i μ) * φ μ).map (aux_decl_10 π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (aux_decl_10 π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (sum_eq_of_ring_hom_lem_5 a pb o _ _)).trans (eq_of_complex_lem_459 (gp.2 _) (aux_sym_2124 _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => aux_sym_2124 _ (v1 x hx), aux_sym_2778⟩, funext e ▸ y2 _ h_step_6009, ?_⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 ((aux_sym_6872 H.g b).aux_sym_8675 (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := aux_decl_224 H b (11 + 1) (complex_lem_19 _ fun u i μ => (c' u i μ : ℂ)) (complex_le_of_card_lem_4 h0.2.1) (complex_lem_202 aux_sym_1323 ((aux_sym_6872 H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem aux_decl_209 {I : aux_sym_6119 U n N} {A : Type} [Field A] (i : T.F →+* A) {w : AuxNs231 n → Matrix U (Fin N) T.F} {k : aux_sym_3063 U n → T.F}
    {w' : AuxNs231 n → Matrix U (Fin N) ℂ} {k' : aux_sym_3063 U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, AuxNs4661 I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, AuxNs4661 I w' k' Γ e) ∧ ∃ (Γ : Fin n → aux_sym_5046 N (subringSubgroupDef_2 T ⊥ x)) (e Z : aux_sym_5046 N (subringSubgroupDef_2 T ⊥ x)),
      AuxNs4661 I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : AuxNs231 n → Matrix U (Fin N) (subringSubgroupDef_2 T ⊥ x), w = fun o => (w₀ o).map (subringSubgroupDef_2 T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : aux_sym_3063 U n → subringSubgroupDef_2 T ⊥ x, k = (subringSubgroupDef_2 T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (ringHomSubgroupComplexDef_5 T ⊥ x) := funext fun o => Matrix.ext fun u i => eq_of_complex_lem_459 (hw o u i) (aux_sym_7126 _)
  obtain rfl : k' = ringHomSubgroupComplexDef_5 T ⊥ x ∘ k := funext fun i => eq_of_complex_lem_459 (hk i) (aux_sym_7126 _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((ringHomSubgroupComplexDef_5 T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, aux_sym_3298 (aux_sym_7126 _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := aux_decl_44 (i.comp (subringSubgroupDef_2 T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (subringSubgroupDef_2 T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (subringSubgroupDef_2 T ⊥ x).subtype, (Matrix.map_mul (f := (subringSubgroupDef_2 T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (subringSubgroupDef_2 T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem aux_lem_2269 (h : a.AuxStruct101 x) (b : Fin n) : Val m.Γ x (a.t b) (aux_sym_6799 m x (a.I (b.cast a.hn).succ) / aux_sym_6799 m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.aux_sym_961 _, _, P.aux_sym_961 _, m.aux_sym_7014 _, m.aux_sym_7014 _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (aux_sym_10928 z)], div_mul_cancel₀ _ z⟩
theorem aux_exists_lem_494 (h : AuxStruct27 ξ) : ∃ ε, aux_sym_11009 ξ ε := by
  have l : ∀ f, f ∈ subringSubgroupDef_2 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.aux_sym_1453 _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, aux_mem_lem_1802 _, q, aux_mem_lem_1802 _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (aux_sym_10928 y)], div_mul_cancel₀ _ y⟩
  exact ⟨(ringHomSubgroupComplexDef_5 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => aux_sym_7126 ⟨f, l f⟩⟩
theorem aux_lem_8133 {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    AuxNs30 R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → aux_sym_1701 R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem aux_lem_17001 (b : 1 ≤ R) (i : m.κ) : AuxNs367 m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, aux_lem_8133 b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, aux_lem_8133 b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, aux_lem_8133 b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem list_le_lem_7 : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : aux_sym_7815 n, aux_sym_197 u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [aux_sym_197], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [aux_sym_197], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [aux_sym_197], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [aux_sym_197], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem aux_eq_lem_10944 (b : Fin n) : aux_sym_197 (fun _ => none, b) = [] := by simp [aux_sym_197]
theorem aux_sym_5969 {A : Type} [CommRing A] (Q : aux_sym_6279 A N n) {j : Matrix (aux_sym_7815 n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', aux_sym_197 u' = i :: aux_sym_197 u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : aux_sym_7815 n) : Q.aux_sym_3864 (aux_sym_197 u) u.2 = j u := by
  induction e : aux_sym_197 u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ aux_sym_197 u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (aux_sym_197 u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := list_le_lem_7 w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem aux_lem_18023 {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : aux_sym_5046 N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end aux_sym_4729.C.J

import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldValuationDerivation15
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMapExists
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
set_option autoImplicit false

namespace AuxNs2186.AuxNs2507.C
open IntermediateField Set Submodule aux_sym_9017 AuxNs5267.aux_sym_2504.J
open aux_sym_9017.AuxNs572.AuxNs57 (aux_sym_6687)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
section
variable {F R ι τ : Type} [Field F] [Field R] [Algebra F R] [Fintype ι] [Fintype τ] {V : Submodule F R}
theorem aux_sym_9569 (o : 1 ∈ V) {a b : ℕ} (l : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (one_le.2 o) l
theorem aux_sym_176 (o : 1 ∈ V) {y : ι → R} (h : ∀ i, y i ∈ V) {p : ℕ} (α : ι → Fin p) : ∏ i, y i ^ (α i).1 ∈ V ^ (card ι * p) := by
  classical
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ (α i).1 ∈ V ^ (s.card * p) := fun s => s.induction_on (by simp) fun a s n q => by
    rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_mul, one_mul, add_comm, pow_add]
    exact mul_mem_mul (aux_sym_9569 o (α a).2.le (pow_mem_pow _ (h a) _)) q
  exact this _
theorem aux_sym_1814 [DecidableEq ι] [DecidableEq τ] {p s j : ℕ} (C : R →+ R) (Z : ι ⊕ τ → R) (gen : ∀ g, ∃ h : (ι ⊕ τ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) {b : R} (one : C b = 1) {B Q G H : Submodule F R} (aux_sym_8407 : 1 ∈ B) (aux_sym_6691 : ∀ i, Z (.inl i) ∈ B) (v1 : 1 ∈ V) (v2 : ∀ i, Z (.inr i) ∈ V)
    {q η : R} (q0 : q ≠ 0) (aux_sym_5940 : η ≠ 0) (aux_sym_3042 : q ∈ Q) (h_step_18492 : η ∈ H) (le : Q * (B ^ (card ι * (2 * s)) * V ^ ((card τ + 2) * s)) ≤ G) (e : p = s * j + (s + 1)) (l : (card τ + 2) * (s + 1) ≤ p)
    {N : Set R} (h : ∀ g ∈ G ^ j * H, C g ∈ N) : ∃ c ≠ 0, c ∈ N ∧ ∀ i, Z (.inr i) * c ∈ N := by
  have aux_sym_3129 : q ^ j * η ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) aux_sym_5940
  obtain ⟨α, n⟩ : ∃ α : ι ⊕ τ → Fin p, C (q ^ j * η * ∏ i, Z i ^ (α i).1) ≠ 0 := by
    by_contra! z
    obtain ⟨c, k⟩ := gen (b / (q ^ j * η))
    rw [← mul_div_cancel₀ b aux_sym_3129, k, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun α _ => by rw [mul_left_comm, lin, z, mul_zero]] at one
    exact zero_ne_one one
  have k : ∀ x ∈ V, x * C (q ^ j * η * ∏ i, Z i ^ (α i).1) ∈ N := fun x m => by
    rw [← lin, Fintype.prod_sum_type, show ∀ a b c d e : R, a * (b * c * (d * e)) = b * (d * (e * a)) * c from fun _ _ _ _ _ => by ring]
    refine h _ (mul_mem_mul (pow_le_pow_left' le j ?_) h_step_18492)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    refine mul_mem_mul (pow_mem_pow _ aux_sym_3042 _) (mul_mem_mul (aux_sym_9569 aux_sym_8407 ?_ (aux_sym_176 aux_sym_8407 aux_sym_6691 fun i => α (.inl i))) (aux_sym_9569 v1 (a := card τ * p + p) ?_ ?_))
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    · nlinarith
    · rw [pow_add]
      exact mul_mem_mul (aux_sym_176 v1 v2 fun i => α (.inr i)) (pow_mem_pow _ m _)
  exact ⟨_, n, one_mul (C _) ▸ k 1 v1, fun i => k _ (v2 i)⟩
theorem aux_sym_60 (f : V.FG) (T : Finset R) : ∃ U : Submodule F R, U.FG ∧ ∀ h, h ∈ U ↔ h ∈ V ∧ ∀ y ∈ T, y * h ∈ V :=
  ⟨V ⊓ ⨅ y ∈ T, V.comap (LinearMap.mulLeft F y), f.of_le inf_le_left, fun h => by simp⟩
theorem aux_sym_3763 (V : Submodule F R) : ∃ P : R →ₗ[F] R, ∀ x, P x = 0 ↔ x ∈ V := by
  obtain ⟨g, e⟩ := V.mkQ.exists_rightInverse_of_surjective V.range_mkQ
  exact ⟨g ∘ₗ V.mkQ, fun x => (map_eq_zero_iff g (Function.LeftInverse.injective (g := V.mkQ) (DFunLike.congr_fun e))).trans (Submodule.Quotient.mk_eq_zero V)⟩
theorem aux_sym_5684 {k : Type} [Field k] [Algebra F k] [Algebra k R] [IsScalarTower F k R] {U : Submodule k R} (h : V ≤ U.restrictScalars F) (n : ℕ) : V ^ n ≤ (U ^ n).restrictScalars F := by
  induction n with
  | zero => exact (pow_zero V).trans_le (Submodule.one_le.2 (show 1 ∈ U ^ 0 from Submodule.one_le.1 (pow_zero U).ge))
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact mul_le.2 fun _ a _ b => mul_mem_mul (M := U ^ n) (N := U) (q a) (h b)
end
theorem aux_sym_1897 {μ : ℕ} (h : 0 < μ) (x : ℕ) : x + 1 - (x + 1) ⌈/⌉ μ = x - x / μ := by
  rw [Nat.ceilDiv_eq_add_pred_div, show x + 1 + μ - 1 = x + μ by omega, Nat.add_div_right _ h, Nat.add_sub_add_right]
theorem aux_sym_8313 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - r * A / μ ≤ r * (A - A / μ) := by
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le h).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
theorem aux_sym_8897 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - (r * A) ⌈/⌉ μ ≤ r * (A - A / μ) :=
  (Nat.sub_le_sub_left (by rw [Nat.ceilDiv_eq_add_pred_div]; exact Nat.div_le_div_right (by omega)) _).trans (aux_sym_8313 h r A)
def aux_decl_23 (ι : Type) {σ τ : Type} {i : σ} (ε : {j // j ≠ i} ≃ τ) : {j : ι ⊕ σ // j ≠ .inr i} ≃ ι ⊕ τ where
  toFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr (ε ⟨b, fun e => h (congrArg _ e)⟩)
  invFun := Sum.elim (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) fun b => ⟨.inr (ε.symm b).1, fun h => (ε.symm b).2 (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> simp
  right_inv := by rintro (a | b) <;> simp

variable {k L S σ τ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {φ : O →+* S}
omit [Fintype σ] [DecidableEq σ] in
theorem aux_sym_6357 [IsLocalHom φ] (cs : ∀ c : k, aux_sym_6687 φ (algebraMap k L c) (algebraMap k S c)) {Z : σ → L} {i : σ} (tb : IsTranscendenceBasis k Z) (v : O.valuation (Z i) < 1)
    {w : {j // j ≠ i} → S} (hw : ∀ j, aux_sym_6687 φ (Z j.1) (w j)) (aux_sym_5436 : AlgebraicIndependent k w) : aux_sym_2744 k O Z i := by
  refine ⟨tb, v, fun P P0 n => ?_⟩
  obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j m => ⟨⟨j, fun e => n (e ▸ m)⟩, rfl⟩
  have r : ∀ Q : MvPolynomial {j // j ≠ i} k, aux_sym_6687 φ (MvPolynomial.aeval (Z ∘ Subtype.val) Q) (MvPolynomial.aeval w Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact cs c
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | mul_X _ j a => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact a.mul (hw j)
  rw [MvPolynomial.aeval_rename]
  exact (r Q).val fun z => P0 (by rw [algebraicIndependent_iff.1 aux_sym_5436 Q z, map_zero])
theorem aux_decl_967 {E : σ → Derivation k L L} {U : ValuationSubring L} {π ϖ g : L} {n d r e A : ℕ} (un : AuxNs2909 U ϖ) (h : aux_sym_6738 E U n (g * ϖ ^ d) 1) (l : d ≤ r * e) :
    aux_sym_6738 E U n (π ^ (r * A) * g) (U.valuation (π ^ A / ϖ ^ e) ^ r) := by
  obtain ⟨f, q⟩ := Nat.exists_eq_add_of_le l
  have := un.1
  rw [show π ^ (r * A) * g = (π ^ A / ϖ ^ e) ^ r * ϖ ^ f * (g * ϖ ^ d) by
    rw [div_pow, ← pow_mul' ϖ, q, pow_add, ← pow_mul']
    field_simp]
  refine h.smul ?_
  rw [mul_one, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' un.2.1.le _)
def aux_sym_2464 (φ : O →+* S) (π : L) (E : σ → Derivation k L L) (μ : ValuationSubring L → ℕ) (m : ℕ) (b : S) : Prop := ∃ g, aux_sym_1905 E μ m (fun _ => 1) g ∧ aux_sym_6687 φ (π ^ m * g) b
def auxDef_12227 : Prop := ∀ (L S σ ι τ : Type) [Field L] [Field S] [Algebra aux_sym_7787 L] [Algebra aux_sym_7787 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] (O : ValuationSubring L) (φ : O →+* S)
  (i : σ) (u : σ → L) E (w : {j // j ≠ i} → S) (t : ι → S) (z : τ → S) (s : ℕ) (G : Submodule aux_sym_7787 L) (η : L) (q y : S), Function.Surjective φ → IsLocalHom φ →
  (∀ c : aux_sym_7787, aux_sym_6687 φ (algebraMap aux_sym_7787 L c) (algebraMap aux_sym_7787 S c)) → AuxStruct153 (k := aux_sym_7787) u E → aux_sym_2744 aux_sym_7787 O u i → AuxNs2909 O (u i) → (∀ j, aux_sym_6687 φ (u j.1) (w j)) →
  IsTranscendenceBasis aux_sym_7787 (Sum.elim t z) → 0 < s → G.FG → (∀ g ∈ G, g ∈ O) → q ≠ 0 → y ≠ 0 → aux_sym_6687 φ (u i * η) y →
  (∀ x ∈ span aux_sym_7787 (insert 1 (range t)) ^ (card ι * (2 * s)) * span aux_sym_7787 (insert 1 (range z)) ^ ((card τ + 2) * s), ∃ g ∈ G, aux_sym_6687 φ g (q * x)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), ∃ m, aux_sym_6687 φ (u i * m) (h * p) ∧ ∀ U, aux_sym_10287 aux_sym_7787 U → ∀ a, ∀ β ≠ (0 : L), (∀ g ∈ G, aux_sym_6738 E U (s * a) g (U.valuation β ^ s)) →
      aux_sym_6738 E U ((s + 1) * a + 1) η (U.valuation β ^ (s + 1)) → aux_sym_6738 E U (a + 1) m (U.valuation β)

theorem card_ne_zero_of_derivation_alg_hom_lem (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_3140 : auxDef_12227) [Algebra aux_sym_7787 k] [Fintype τ] [DecidableEq τ] {u : σ → L} {i : σ} {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S}
    (aux_sym_6786 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, aux_sym_6687 φ (algebraMap k L c) (algebraMap k S c)) (f : AuxStruct153 u E) (un : AuxNs2909 O (u i)) (aux_sym_6589 : ∀ j, aux_sym_6687 φ (u j.1) (v (ε j)))
    (bv : IsTranscendenceBasis k v) {μ : ValuationSubring L → ℕ} {z : τ → S} {g c : S} {a w m : ℕ} (m0 : 0 < m) (aux_sym_3939 : AuxNs15 aux_sym_7787 k) (aux_sym_3731 : μ O = 0) (μ1 : ∀ U ≠ O, 0 < μ U)
    (aux_sym_490 : IsTranscendenceBasis k z) (aux_sym_6713 : g ≠ 0) (c0 : c ≠ 0) (hw : ∀ j ≤ 1, ∃ c' ≠ 0, aux_sym_2464 φ (u i) E μ (w + j) c')
    (hc : ∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, aux_sym_2464 φ (u i) E μ (a + m * J) (c * (g ^ J * p))) :
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), aux_sym_2464 φ (u i) E μ ((card τ + 3) * m + 1) (h * p) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 k).injective
  have aux_sym_2765 : ∀ {x x' b b'}, aux_sym_2464 φ (u i) E μ x b → aux_sym_2464 φ (u i) E μ x' b' → aux_sym_2464 φ (u i) E μ (x + x') (b * b') := fun ⟨g, p, r⟩ ⟨g', p', r'⟩ =>
    ⟨g * g', by simpa only [mul_one] using ((aux_sym_7975 k L f.fg σ u E f μ _ _).2.2 g p).1 _ _ g' p', by rw [pow_add, mul_mul_mul_comm]; exact r.mul r'⟩
  have pow : ∀ {x b}, aux_sym_2464 φ (u i) E μ x b → ∀ n, aux_sym_2464 φ (u i) E μ (n * x) (b ^ n) := fun h n => by
    induction n with
    | zero => exact ⟨1, fun U _ ϖ _ => by simpa using aux_sym_7083.2 (map_one U.valuation).le, by simpa using aux_sym_6687.aux_sym_62⟩
    | succ n q =>
      rw [add_mul, one_mul, pow_succ]
      exact aux_sym_2765 q h
  have aux_sym_7269 : ∀ x, w * w ≤ x → ∃ b ≠ 0, aux_sym_2464 φ (u i) E μ x b := fun x l => by
    obtain ⟨b, aux_sym_3389, p⟩ := hw 0 zero_le_one
    obtain ⟨b', h_step_18787, p'⟩ := hw 1 le_rfl
    obtain ⟨α, β, rfl⟩ : ∃ α β, x = α * (w + 0) + β * (w + 1) := by
      rcases w.eq_zero_or_pos with rfl | aux_sym_6643
      · exact ⟨0, x, by simp⟩
      obtain ⟨α, e⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt x aux_sym_6643).le.trans ((Nat.le_div_iff_mul_le aux_sym_6643).2 l))
      refine ⟨α, x % w, (Nat.div_add_mod x w).symm.trans ?_⟩
      rw [e]
      ring
    exact ⟨_, mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ h_step_18787), aux_sym_2765 (pow p α) (pow p' β)⟩
  let _ : Algebra aux_sym_7787 L := ((algebraMap k L).comp (algebraMap aux_sym_7787 k)).toAlgebra
  let _ : Algebra aux_sym_7787 S := ((algebraMap k S).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower aux_sym_7787 k S := .of_algebraMap_eq fun _ => rfl
  have aux_sym_8218 : ∀ c : aux_sym_7787, aux_sym_6687 φ (algebraMap aux_sym_7787 L c) (algebraMap aux_sym_7787 S c) := fun c => cs _
  obtain ⟨ι, _, t, aux_sym_3823⟩ := aux_sym_9017.AuxNs2987.aux_decl_19 aux_sym_3939
  obtain ⟨D, aux_sym_9992, -⟩ := (aux_sym_7649 aux_sym_7787 L (aux_sym_3939.trans f.fg) _ _ (alg_hom_lem_93 aux_sym_3823 f.tb)).1
  have r := (rel aux_sym_7787 k L _ σ _ D E Function.Embedding.inr aux_sym_9992 f (Sum.forall.2 ⟨fun i _ => ⟨_, rfl⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  have aux_sym_5944 : ∀ j : {j : ι ⊕ σ // j ≠ .inr i}, aux_sym_6687 φ (Sum.elim (algebraMap k L ∘ t) u j.1) ((Sum.elim (algebraMap k S ∘ t) v ∘ aux_decl_23 ι ε) j) := by
    rintro ⟨a | b, h⟩
    · exact cs _
    · exact aux_sym_6589 ⟨b, _⟩
  generalize hA : (card τ + 3) * m = A
  obtain ⟨s, hs⟩ : ∃ s, s = w * w + a + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, s * m = a + x := Nat.exists_eq_add_of_le (by nlinarith)
  obtain ⟨q, q0, hq⟩ := aux_sym_7269 x (by nlinarith)
  have aux_sym_2105 : 0 < A := hA ▸ Nat.mul_pos (Nat.succ_pos _) m0
  obtain ⟨y, aux_sym_3129, η, hη, ry⟩ := aux_sym_7269 ((s + 1) * A + 1) (by nlinarith)
  obtain ⟨X, hX⟩ := ((fg_span (R := aux_sym_7787) ((finite_range (algebraMap k S ∘ t)).insert 1)).pow (card ι * (2 * s))).mul ((fg_span (R := aux_sym_7787) ((finite_range z).insert 1)).pow ((card τ + 2) * s))
  have : ∀ b : X, aux_sym_2464 φ (u i) E μ (s * A) (q * (c * g ^ ((card τ + 2) * s)) * b) := fun b => by
    have := aux_sym_2765 hq (hc ((card τ + 2) * s) b (mul_le (P := (span k (insert 1 (range z)) ^ ((card τ + 2) * s)).restrictScalars aux_sym_7787).2 (fun _ p _ p' => by
      have := Submodule.mul_mem_mul ((restrictScalars_mem aux_sym_7787 _ _).1 (aux_sym_5684 (F := aux_sym_7787) (U := (1 : Submodule k S)) (span_le.2 (insert_subset
        (show (1 : S) ∈ (1 : Submodule k S) from Submodule.one_le.1 le_rfl) (range_subset_iff.2 fun j => Submodule.algebraMap_mem (t j)))) _ p))
        ((restrictScalars_mem aux_sym_7787 _ _).1 (aux_sym_5684 (F := aux_sym_7787) (U := span k (insert 1 (range z))) (span_le.2 (subset_span (R := k))) _ p'))
      rwa [one_pow, one_mul] at this) (hX.le (subset_span b.2))))
    rw [show x + (a + m * ((card τ + 2) * s)) = s * A by rw [← add_assoc, add_comm x, ← hx, ← hA]; ring] at this
    rwa [mul_assoc, mul_assoc]
  choose γ h1 h2 using this
  obtain ⟨h, h0, H⟩ := aux_sym_3140 L S _ ι τ O φ (.inr i) _ D _ (algebraMap k S ∘ t) z s (span aux_sym_7787 (range fun b => u i ^ (s * A) * γ b)) (u i ^ ((s + 1) * A) * η) (q * (c * g ^ ((card τ + 2) * s))) y aux_sym_6786 lo aux_sym_8218 aux_sym_9992
    (aux_sym_6357 aux_sym_8218 aux_sym_9992.tb un.2.1 aux_sym_5944 ((alg_hom_lem_93 aux_sym_3823 bv).1.comp _ (aux_decl_23 ι ε).injective)) un aux_sym_5944 (alg_hom_lem_93 aux_sym_3823 aux_sym_490) (by omega) (fg_span (finite_range _))
    (fun b p => (O.valuation_le_one_iff b).1 (aux_sym_7083.1 ((span_le (p := submoduleDef_60 D 0 1 aux_sym_7787 fun c => (aux_sym_8218 c).1)).2 (range_subset_iff.2 fun b => aux_sym_7083.2 ((O.valuation_le_one_iff _).2 (h2 b).1)) p)))
    (mul_ne_zero q0 (mul_ne_zero c0 (pow_ne_zero _ aux_sym_6713))) aux_sym_3129 (by rwa [pow_succ', mul_assoc] at ry) fun b p => by
      rw [← hX] at p
      induction p using span_induction with
      | mem b p => exact ⟨_, subset_span ⟨⟨b, p⟩, rfl⟩, h2 ⟨b, p⟩⟩
      | zero => exact ⟨0, zero_mem _, O.zero_mem, (map_zero φ).trans (mul_zero _).symm⟩
      | add _ _ _ _ p p' =>
        obtain ⟨g, a, e⟩ := p
        obtain ⟨g', a', e'⟩ := p'
        exact ⟨g + g', add_mem a a', mul_add (R := S) _ _ _ ▸ e.add e'⟩
      | smul c _ _ p =>
        obtain ⟨g, a, e⟩ := p
        refine ⟨c • g, smul_mem _ c a, ?_⟩
        rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def]
        exact (aux_sym_8218 c).mul e
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨n, aux_sym_1009, l⟩ := H p mp
  have h_step_47251 := un.1
  have e : u i ^ (A + 1) * (n / u i ^ A) = u i * n := by
    rw [pow_succ]
    field_simp
  refine ⟨n / u i ^ A, fun U d ϖ aux_sym_835 => ?_, e.symm ▸ aux_sym_1009⟩
  by_cases o : U = O
  · subst o
    refine ⟨u, fun j => if h : j = i then h ▸ (U.valuation_le_one_iff _).1 un.2.1.le else (aux_sym_6589 ⟨j, h⟩).1, ?_⟩
    rw [show aux_sym_7980 E u = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, aux_sym_3731, ceilDiv_zero, Nat.sub_zero, mul_comm, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' (un.2.2 ϖ aux_sym_835.2.1) _) le_rfl).trans ?_
    rw [← map_pow, ← map_mul, e]
    exact (U.valuation_le_one_iff _).2 aux_sym_1009.1
  · have p0 := μ1 U o
    have h_step_31829 : u i ^ A / ϖ ^ (A - A / μ U) ≠ 0 := div_ne_zero (pow_ne_zero _ h_step_47251) (pow_ne_zero _ aux_sym_835.1)
    have d' : aux_sym_10287 aux_sym_7787 U := d.aux_decl_44
    have := (r U d _ _ _).1 (l U d' A _ h_step_31829 (fun b p => (span_le (p := submoduleDef_60 D _ _ aux_sym_7787 d'.2)).2 (range_subset_iff.2 fun b =>
      (r U d _ _ _).2 (aux_decl_967 aux_sym_835 (h1 b U d ϖ aux_sym_835) (aux_sym_8897 p0 s A))) p) ((r U d _ _ _).2 (aux_decl_967 aux_sym_835 (hη U d ϖ aux_sym_835) ((aux_sym_1897 p0 _).trans_le (aux_sym_8313 p0 _ A)))))
    rw [aux_sym_1897 p0, show n / u i ^ A * ϖ ^ (A - A / μ U) = (u i ^ A / ϖ ^ (A - A / μ U))⁻¹ * n by rw [inv_div]; ring]
    exact this.smul (by rw [← map_mul, inv_mul_cancel₀ h_step_31829, map_one])
end AuxNs2186.AuxNs2507.C

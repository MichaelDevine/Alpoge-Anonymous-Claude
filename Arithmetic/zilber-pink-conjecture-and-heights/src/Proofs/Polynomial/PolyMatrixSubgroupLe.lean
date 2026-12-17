import Proofs.Polynomial.PolyMatrixSubgroupDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Ab.H
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_3628 AuxNs196)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : AuxStruct54) (l : aux_sym_5046 D.n ℚ) (r : Fin D.n → AuxNs196 g ℚ) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g) (𝒥 : aux_sym_3583 D.n ℝ → ℂ)
  (Γ : Subgroup (aux_sym_5527 D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem aux_le_lem_7525 (aux_sym_5739 : AuxNs4862) (aux_sym_4477 : AuxNs4294) (aux_sym_4363 : AuxNs4183) {D₀ H₀ : AuxStruct54} {t₀ φ₀ c₀} (s₀ : auxDef_194 D₀) (i₀ : D₀.AuxNs199 D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : MatrixStruct4 D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 65) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (q' : ℚ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 65) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (p : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 65) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c)))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι (fun _ => t₀) (fun _ => t) → AuxNs2478 D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      AuxNs149 (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' h_step_48746 Γ', MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) ∧ matrixDef_334 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ aux_sym_8415 H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.AuxNs199 D l ∧ l * l = 1) ∧
        AuxNs149 M N b e (p' * a) (q * q') H 1 r' (fun x => τ (aux_sym_816 φ x + aux_sym_816 (α * ι) c₀)) h_step_48746 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∃ γ' ∈ Γ', ∀ y, aux_sym_816 φ (aux_sym_47 γ' y) + aux_sym_816 (α * ι) c₀ = aux_sym_47 γ (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀)) ∧
        ∀ k c₂, AuxNs2654 H (fun x => τ (aux_sym_816 φ x + aux_sym_816 (α * ι) c₀)) M (N * (p' * a)) (N * b) (h_step_48746 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          AuxNs2654 D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', aux_sym_5739⟩ := aux_sym_5739 D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, aux_sym_4477⟩ := aux_sym_4477 n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, aux_sym_4363⟩ := aux_sym_4363 q' n g q
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c)))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 c₁) (aux_sym_4729.aux_sym_10314.aux_sym_326 65) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c)))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 c₃) (aux_sym_4729.aux_sym_10314.aux_sym_326 65) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  obtain ⟨e, he⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using aux_le_lem_928 (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s aux_sym_9054 aux_sym_10091 ex ia la aux_sym_5243 o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, h_step_42661, kl, aux_sym_3428, aux_sym_1247, dl, lv, sp⟩ := aux_sym_5739 D ι X t X α l s aux_sym_9054 aux_sym_10091 ex ia la
  obtain ⟨Γ', aux_sym_5988, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, aux_sym_9735, h_step_45359, hj⟩ := aux_sym_4477 D H l φ _ aux_sym_9054 s aux_sym_3428 aux_sym_1247 u kl
  generalize aux_sym_816 (α * ι) c₀ = z at *
  obtain ⟨ψ, aux_sym_1850⟩ := aux_lem_32772 u
  have fx : ∀ y ∈ H.X, aux_sym_816 φ y + z ∈ aux_sym_4831 D (aux_sym_1372 l) := fun y m => u.aux_sym_4418.le ⟨y, m, rfl⟩
  obtain ⟨aux_sym_1305, cm⟩ : aux_sym_4831 D (aux_sym_1372 l) ⊆ aux_sym_4831 D (aux_sym_1372 l₀) ∧ ∀ γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ → aux_sym_3395 γ * l₀ = l₀ * aux_sym_3395 γ := by
    rcases aux_sym_5243 with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => aux_sym_773.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have aux_sym_3336 : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (aux_lt_lem_909 aux_lem_6194 aux_lem_11768 (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∀ y, aux_sym_816 φ (aux_sym_47 γ' y) + z = aux_sym_47 γ (aux_sym_816 φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← aux_sym_6759, ← aux_eq_lem_8987, ← a, aux_eq_lem_8987, aux_sym_6759, aux_sym_47, aux_sym_47, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have aux_sym_2646 : ∀ y i, aux_sym_5955 H (fun x => τ (aux_sym_816 φ x + z)) M (N * b) ((fun y => 𝒥 (aux_sym_816 φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * aux_sym_5955 D τ M (N * b) (𝒥 ^ N) (aux_sym_816 φ y + z) i := fun y i => by simp only [aux_sym_5955, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∀ y ∈ H.X, ∀ k,
      j (aux_sym_47 γ' y) ^ (a * N * k) * D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_816 φ y + z) ^ (N * (p * a) * k) =
        H.aux_sym_9256 (aux_sym_364 H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (aux_sym_816 φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans aux_sym_9054), by omega,
    aux_lem_22153 h_step_42661 (by omega), ⟨aux_sym_3428, aux_sym_1247⟩, ⟨aux_lem_30744 (aux_sym_4363 D l₀ r τ (X + (3 * X + 2) ^ c₁) aux_sym_9054 s (aux_lem_22153 aux_sym_10091 (by omega)).2.2.2.2.1
      (aux_lem_30744 o.aux_sym_3836 (by omega)) l H φ z aux_sym_1305 aux_sym_3428 aux_sym_1247 (aux_lem_9774 dl (by omega)) u d1 kl) (by omega),
      ⟨aux_sym_8660 ((hl _).2 ⟨𝒥, o.aux_sym_10648.1, fun _ _ => rfl⟩) aux_sym_9735.1 a, o.aux_sym_10648.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨aux_sym_5988.1, aux_sym_5988.2.1, aux_sym_5988.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, aux_sym_9003, F, ⟨f1, f2⟩, aux_sym_2616⟩ => ?_⟩
  · rw [← k.2 _ (aux_sym_1305 (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine of_complex_lem_642 (o.fr γ m' (cm γ a2) _ _ (aux_sym_1305 (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (aux_sym_3336 _ (aux_sym_9938 (aux_decl_416 (aux_sym_5988.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, aux_sym_2646, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, aux_sym_2646, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.aux_sym_9256 _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (aux_sym_3336 y m)
  have aux_sym_5355 := fun i => (aux_sym_10006 H).mul_mem (aux_iff_lem_1079.1 (f1 i)).1 ((aux_sym_10006 H).pow_mem h_step_45359 (a * N * k))
  choose G aux_sym_10825 G2 using fun i => (hl _).1 (aux_sym_5355 i).1
  have aux_sym_8878 : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (aux_sym_816 φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, aux_sym_9003.trans (by exact_mod_cast aux_decl_53 (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨aux_sym_10825 i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := aux_sym_5355 i
    obtain ⟨C', h'⟩ := aux_sym_3151 ψ (-aux_sym_816 ψ z) C J
    refine ⟨C', J, u.aux_sym_4418 ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (aux_sym_1850 y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.aux_sym_4418 ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (aux_sym_9938 (aux_decl_416 (aux_sym_5988.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← aux_sym_8878 i _ (aux_sym_9938 (aux_decl_416 (aux_sym_5988.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← aux_sym_8878 i y v]
    exact (aux_iff_lem_1079.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := aux_sym_3151 φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (aux_sym_816 φ y + z)) (aux_iff_lem_1079.2 ⟨(aux_sym_10006 H).mul_mem ((aux_sym_10006 H).pow_mem aux_sym_9735 _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.aux_sym_4418 ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (aux_sym_773.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => aux_sym_8878 i y m)
  obtain ⟨y, m, rfl⟩ := u.aux_sym_4418.ge ⟨v'.1.1, v⟩
  refine of_complex_lem_642 (aux_sym_2616 _ y (aux_eq_lem_8227 y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast aux_decl_53 (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, aux_sym_2646, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (aux_sym_8878 i y m)
end aux_sym_6671.aux_sym_6529.Ab.H

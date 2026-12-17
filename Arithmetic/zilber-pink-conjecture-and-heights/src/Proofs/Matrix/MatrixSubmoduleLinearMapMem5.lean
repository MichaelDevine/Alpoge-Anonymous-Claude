import Proofs.Matrix.MatrixSubmoduleLinearMap88
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinearMapExists4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
section
variable {n W : ℕ} {D H : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : aux_sym_3583 D.n ℝ} {q : ℚ}
  {y : aux_sym_3583 H.n ℝ} {γ : aux_sym_5527 D.n} {γ' : aux_sym_5527 H.n}
namespace aux_sym_7591
variable (I : aux_sym_7591 n W D H l φ ψ c q)
include I
end aux_sym_7591
theorem aux_lem_11906 (w : AuxNs2779) (z : AuxNs600) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 12) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun k => ∀ W D H l φ ψ c q, aux_sym_7591 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (aux_sym_5458 H W y → aux_sym_5458 D (W ^ k) (aux_sym_4062 φ *ᵥ y + c)) ∧ (aux_sym_5458 D W (aux_sym_4062 φ *ᵥ y + c) → aux_sym_5458 H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := aux_eq_zero_lem_1970 w z n
  obtain ⟨c2, b⟩ := aux_eq_zero_lem_1862 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, aux_sym_7098⟩ := a H W y (aux_sym_3395 1) I.o' s (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans I.o.2.2.2))
      ((aux_sym_4863 1 y).symm.trans ((congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, aux_sym_9222⟩ := I.aux_eq_zero_lem_670 (k := c1 + 2) m (s1.trans (aux_subset_lem_18 (aux_sym_5684 I.o.aux_sym_105 (by omega)))) aux_sym_7098
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.aux_sym_208 m).1 t1 (aux_sym_9222 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := a D W _ l I.o s I.L.i I.dl (I.L.aux_sym_208 m).2
  obtain ⟨k, aux_sym_5270, e⟩ := I.L.aux_sym_9054 I.dp I.aux_sym_2416 m
  refine b H _ y ((k • (aux_sym_4062 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ aux_sym_5270).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • aux_sym_4062 ψ *ᵥ u, k • aux_sym_4062 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.aux_sym_2362 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.aux_decl_167, I.L.aux_sym_6272, add_zero] using
    apply_mem_span_image_of_mem_span (k • (aux_sym_4062 ψ).mulVecLin) aux_sym_7098
end
variable {D H : AuxStruct54} {n W : ℕ} {T r : ℝ}
theorem aux_mem_lem_1738 (h : AuxNs2640) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 33) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun k => ∀ W D l y, AuxNs149 n W D → D.AuxNs199 D l → matrixDef_334 W l → y ∈ aux_sym_4831 D (aux_sym_1372 l) →
    ∃ x ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, aux_lem_18024 a.2.1
    ((aux_sym_6826 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem aux_exists_lem_91 (h : AuxNs2640) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 34) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun k => ∀ W D, AuxNs149 n W D → ∃ x, AuxNs5263 D (W ^ (k + 1)) x := (aux_mem_lem_1738 h n).aux_lem_508 fun _ h W D o =>
  (h W D (aux_sym_3395 1) _ o (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans o.2.2.2))
    ⟨aux_mem_lem_1004, by rw [aux_eq_lem_4940, aux_eq_lem_9070, one_mulVec]⟩).imp fun _ a => a.2
theorem aux_iff_lem_1570 (w : AuxNs2779) (h : AuxNs2640) (z : AuxNs3929) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 35) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun k => ∀ W D H l φ ψ c q Γ, aux_sym_7591 n W D H l φ ψ c q → AuxNs5727 D Γ W →
    ∃ Γ', AuxNs5727 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ := by
  obtain ⟨c0, s⟩ := aux_exists_lem_517 w n
  obtain ⟨c1, h⟩ := aux_exists_lem_91 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨aux_sym_10146, w⟩ := w n
  obtain ⟨b, h_step_33965, aux_sym_8407, aux_sym_6691⟩ : ∃ b, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (max ((c0 + 1 + 1) * n) (3 * aux_sym_10146 + (1 + (n * 3 + 7))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * aux_sym_10146 + (1 + (n * 3 + 7)) ≤ b := ⟨_, .aux_sym_3724 le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, aux_sym_5344⟩ := h W H I.o'
  have aux_sym_3055 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono aux_sym_3055
  replace v : AuxNs5727 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans aux_sym_3055⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v aux_sym_5344
  have t := I.o.aux_sym_105
  replace aux_sym_3055 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (aux_sym_5527 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', eq_of_matrix_lem_305 e e', eq_of_matrix_lem_305 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [aux_sym_3395], by simp [aux_sym_3395]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, eq_of_matrix_lem_82 e, eq_of_matrix_lem_82 f⟩ }
  have t1 : ∀ δ : H.aux_sym_5807 3, AuxNs5263 H W (aux_sym_4062 (aux_sym_3395 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! aux_lem_19203 (N := 1) (aux_lem_10051 (inv_mem δ.2)).1 (inv_eq_right_inv (aux_eq_lem_12538 δ.1).2 ▸ aux_lem_11501 _) aux_sym_5344
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 aux_sym_8244 _ aux_sym_10718 using fun δ : H.aux_sym_5807 3 => s2 l _ I.L.i (aux_lem_9774 I.dl aux_sym_3055) (I.L.aux_sym_208 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, aux_sym_8753, -⟩ := I.aux_eq_zero_lem_670 (t1 δ).1 subset_rfl (aux_le_lem_6771 B trivial)
    exact aux_sym_8070 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).aux_sym_105 (I.L.aux_sym_208 (t1 δ).1).1 (span_mono u1 aux_sym_8753) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (aux_sym_5684 t aux_sym_8407)))
  have j : Function.Injective fun a : H.aux_sym_5807 3 ⧸ Γ'.subgroupOf (H.aux_sym_5807 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : aux_sym_3395 ((γ δ')⁻¹ * γ δ) = aux_sym_3395 (γ δ')⁻¹ * aux_sym_3395 (γ δ) := aux_eq_lem_4990 _ _
    have e1 : aux_sym_3395 ((γ δ')⁻¹ * γ δ) * l = l * aux_sym_3395 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← aux_sym_8244, e, ← mul_one (p δ').1, ← (aux_eq_lem_12538 (γ δ')).1, ← mul_assoc (p δ').1, aux_sym_8244, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (aux_eq_lem_12538 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.aux_sym_81 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have aux_sym_9577 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have aux_sym_5555 := aux_sym_2930 I.o.1 t ((aux_lem_11007 (v.1 (g1 δ))).2 _ (I.L.aux_sym_208 (t1 δ).1).1) ((aux_lem_11007 (v.1 (g1 δ'))).2 _ (I.L.aux_sym_208 (t1 δ').1).1)
      (e ▸ aux_sym_10718 δ) (aux_sym_10718 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 aux_sym_9577.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), aux_eq_lem_4990, ← mulVec_mulVec, ← mulVec_sub, aux_eq_lem_3448 (aux_lem_11007 (v.1 (g1 δ'))).1, ← aux_eq_lem_4940,
      show aux_sym_1372 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (eq_of_matrix_lem_355 e2 _) (I.aux_sym_9281 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.aux_sym_154, I.L.aux_decl_167, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at aux_sym_5555
    rw [aux_decl_452, aux_eq_lem_9594, aux_sym_4863, mulVec_mulVec, ← aux_eq_lem_15563, show aux_sym_3395 _ * aux_sym_3395 δ'.1⁻¹ = aux_sym_3395 γ' * aux_sym_3395 δ.1⁻¹ from (aux_eq_lem_4990 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (aux_eq_lem_4990 _ _)), aux_eq_lem_15563, ← mulVec_mulVec] at k
    have z0 := (aux_sym_1771 (t1 δ').1).aux_sym_4426 (aux_sym_4062 (aux_sym_3395 γ') *ᵥ aux_sym_4062 (aux_sym_3395 δ.1⁻¹) *ᵥ y - aux_sym_4062 (aux_sym_3395 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k aux_sym_5555 z0
    have aux_sym_3657 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.aux_sym_2416 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left aux_sym_5555 (by positivity)))
    have := (aux_lem_2302 t (by exact_mod_cast aux_sym_6826 I.o.2.2.2 le_rfl le_rfl aux_sym_10146 : (W + W + 2 : ℝ) ^ aux_sym_10146 ≤ _) aux_sym_3657 (by positivity)).trans
      (aux_sym_5684 (j := b + 1) t (aux_sym_6691.trans b.le_succ))
    have aux_sym_9236 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at aux_sym_9236
    exact (aux_sym_9236.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.aux_sym_81 (v.1 a) f
    Units.ext (aux_lem_11936 (aux_decl_336 (aux_sym_332.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (aux_lem_33133 I.o.2.2.2 aux_sym_3055 aux_sym_3055 le_rfl c2)))⟩, fun _ => .rfl⟩
end aux_sym_6671.aux_sym_6529.aux_sym_5268

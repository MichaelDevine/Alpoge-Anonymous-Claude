import Proofs.Padic.PadicPolyMatrix
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 aux_sym_6671.L
open aux_sym_7836 (AuxNs34 aux_sym_10647 aux_sym_3395)
section
variable {p n N N' : ℕ} {Lt : MatrixSumStruct n} {q : auxDef_9580 p} {c c' : ℤ} {h : aux_sym_3583 n ℚ_[q.1.1]} {τ τ' g : aux_sym_5046 n (aux_sym_1633 p)}
theorem AuxNs3969.mul (a : AuxNs3969 N τ) (b : AuxNs3969 N' τ') : AuxNs3969 (N * N') (τ * τ') := ⟨Nat.mul_pos a.1 b.1, a.2.1.mul b.2.1,
  aux_iff_lem_186.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 a.2.2.1 q).aux_lem_3202 (aux_iff_lem_186.1 b.2.2.1 q),
  aux_iff_lem_186.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm, Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 b.2.2.2 q).aux_lem_3202 (aux_iff_lem_186.1 a.2.2.2 q)⟩
theorem aux_lem_9142 (h0 : 0 < N) : AuxNs3969 N (1 : aux_sym_5046 n (aux_sym_1633 p)) := aux_lem_14767 h0 (mul_one _) fun _ => ⟨aux_lem_10046 aux_lem_23791 _, aux_lem_10046 aux_lem_23791 _⟩
theorem AuxNs3969.aux_sym_148 (a : AuxNs3969 N τ) (d : N ∣ N') (h0 : 0 < N') : AuxNs3969 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (aux_lem_9142 (Nat.pos_of_mul_pos_left h0))
theorem AuxNs3969.aux_sym_5536 (a : AuxNs3969 N τ) : AuxNs2410 N τ := ⟨a.1, 1, one_pos, fun k => aux_iff_lem_186.2 fun q => by
  rw [Nat.cast_one, one_smul]; exact (aux_iff_lem_186.1 a.2.2.1 q).pow k⟩
theorem AuxNs2410.mul (a : AuxNs2410 N τ) (b : AuxNs2410 N' τ') (k : Commute τ τ') : AuxNs2410 (N * N') (τ * τ') := by
  obtain ⟨a0, d, d0, a⟩ := a
  obtain ⟨aux_sym_3389, d', d1, b⟩ := b
  refine ⟨Nat.mul_pos a0 aux_sym_3389, d * d', Nat.mul_pos d0 d1, fun m => aux_iff_lem_186.2 fun q => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← smul_mul_smul_comm, ((k.smul_left _).smul_right _).mul_pow, ← smul_mul_smul_comm]
  exact (aux_iff_lem_186.1 (a m) q).aux_lem_3202 (aux_iff_lem_186.1 (b m) q)
theorem AuxNs2410.aux_sym_148 (a : AuxNs2410 N τ) (d : N ∣ N') (h0 : 0 < N') : AuxNs2410 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (aux_lem_9142 (Nat.pos_of_mul_pos_left h0)).aux_sym_5536 (.one_right _)
theorem aux_lem_13406 {θ : aux_sym_5046 n ℚ} (a : aux_sym_10647 N θ) : AuxNs3969 N (aux_sym_4055 p θ) := by
  obtain ⟨h0, h1, A, B, a, b⟩ := a
  have e : aux_sym_4055 p θ * aux_sym_4055 p θ⁻¹ = 1 := by rw [← aux_eq_lem_7517, mul_nonsing_inv _ h1.isUnit, aux_eq_lem_7028]
  exact ⟨h0, .of_mul_eq_one _ e, aux_iff_lem_186.2 fun q => by rw [← aux_eq_lem_9471, ← a]; exact aux_lem_23385 A,
    aux_iff_lem_186.2 fun q => by rw [inv_eq_right_inv e, ← aux_eq_lem_9471, ← b]; exact aux_lem_23385 B⟩
variable (Lt q c h τ) in
def AuxNs2181 : Prop := (∀ q', q' ≠ q → aux_sym_1686 q' τ = 1) ∧ ∀ (x : aux_sym_3583 n ℚ_[q.1.1]) (i : ℤ), ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
  aux_sym_1686 q τ *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
theorem aux_decl_244 (q : auxDef_9580 p) : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
theorem AuxNs2181.mul (a : AuxNs2181 Lt q c h τ) (b : AuxNs2181 Lt q c' h τ') : AuxNs2181 Lt q (c + c') h (τ * τ') :=
  ⟨fun q' e => by rw [map_mul, a.1 q' e, b.1 q' e, mul_one], fun x i e => by
    rw [map_mul, ← mulVec_mulVec, b.2 x i e, mulVec_smul, a.2 x i e, smul_smul, add_mul, zpow_add₀ (aux_decl_244 q), mul_comm]⟩
theorem AuxNs2181.pow (a : AuxNs2181 Lt q c h τ) (k : ℕ) : AuxNs2181 Lt q (k * c) h (τ ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul a
theorem AuxNs2181.aux_decl_130 (a : AuxNs2181 Lt q c h τ) (e : τ' * τ = 1) : AuxNs2181 Lt q (-c) h τ' :=
  ⟨fun q' b => by rw [← Matrix.mul_one (aux_sym_1686 q' τ'), ← a.1 q' b, ← map_mul, e, map_one, a.1 q' b], fun x i b => by
    rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (aux_decl_244 q)), ← mulVec_smul, ← a.2 x i b, mulVec_mulVec, ← map_mul, e,
      map_one, one_mulVec]⟩
theorem AuxNs2181.aux_lem_290 (a : AuxNs2181 Lt q c h τ) (z : AuxNs3573 Lt h) (b : Lie.AuxNs120 Lt g) (f : aux_sym_1686 q g *ᵥ h = h) : Commute τ g := aux_eq_lem_11073 fun q' => by
  rw [map_mul, map_mul]
  by_cases e : q' = q
  · subst e
    refine aux_eq_lem_5356 z fun i x k => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, a.2 x i k, mulVec_smul, a.2 _ i (by rw [← mulVec_smul, ← k, aux_sym_10576.aux_sym_1028 (aux_lem_21868 b q').2, f])]
  · rw [a.1 q' e, Matrix.mul_one, Matrix.one_mul]
theorem of_norm_lem_49 {r : ℝ} {m : ℕ} (hm : ‖((q.1.1 ^ m : ℕ) : ℚ_[q.1.1])‖ * r ≤ 1) (a : aux_sym_4879 r (aux_sym_1686 q g)) (b : ∀ q', q' ≠ q → aux_sym_4879 1 (aux_sym_1686 q' g))
    (q' : auxDef_9580 p) : aux_sym_4879 1 (((q.1.1 ^ m : ℕ) : ℚ_[q'.1.1]) • aux_sym_1686 q' g) := by
  by_cases e : q' = q
  · subst e
    exact fun i j => (a.smul _ i j).trans hm
  · exact aux_lem_10046 (b q' e) _
theorem AuxNs2181.aux_exists_lem_45 (a : AuxNs2181 Lt q c h τ) (e : τ * τ' = 1) : ∃ m, AuxNs3969 (q.1.1 ^ m) τ := by
  obtain ⟨r, -, b⟩ := aux_lt_lem_1093 (aux_sym_1686 q τ)
  obtain ⟨s, -, b'⟩ := aux_lt_lem_1093 (aux_sym_1686 q τ')
  obtain ⟨m, hm⟩ := small q.1.1 (max r s)
  exact ⟨m, aux_lem_14767 (pow_pos q.1.2.pos m) e fun q' =>
    ⟨of_norm_lem_49 hm (fun i j => (b i j).trans (le_max_left _ _)) (fun q' f => a.1 q' f ▸ aux_lem_32784) q',
      of_norm_lem_49 hm (fun i j => (b' i j).trans (le_max_right _ _)) (fun q' f => (a.aux_decl_130 (mul_eq_one_comm.1 e)).1 q' f ▸ aux_lem_32784) q'⟩⟩
theorem AuxNs2181.aux_sym_5536 (a : AuxNs2181 Lt q c h τ) (z : AuxNs3573 Lt h) {A : ℕ}
    (b : ∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → 0 ≤ A + c * i) : AuxNs2410 (q.1.1 ^ A) τ := by
  obtain ⟨r, -, hr⟩ := z.aux_sym_2926
  obtain ⟨m, hm⟩ := small q.1.1 r
  refine ⟨pow_pos q.1.2.pos A, _, pow_pos q.1.2.pos m, fun k => aux_iff_lem_186.2 (of_norm_lem_49
    (g := (((q.1.1 ^ A : ℕ) : aux_sym_1633 p) • τ) ^ k) hm (hr _ fun i x x0 e =>
    ⟨((q.1.1 : ℚ_[q.1.1]) ^ (A + c * i)) ^ k, ?_, ?_⟩) fun q' e => aux_sym_2031.pow (q := q')
      (a := ((q.1.1 ^ A : ℕ) : aux_sym_1633 p) • τ) (aux_lem_10046 (a.1 q' e ▸ aux_lem_32784 : aux_sym_4879 1 (aux_sym_1686 q' τ)) _) k)⟩
  · rw [norm_pow, norm_zpow]
    exact pow_le_one₀ (by positivity) (zpow_le_one₀ (norm_pos_iff.2 (aux_decl_244 q)) (aux_sym_10707 q _) (b i x x0 e))
  · rw [smul_pow, ← Nat.cast_pow, show aux_sym_1686 q (_ • τ ^ k) = (((q.1.1 ^ A) ^ k : ℕ) : ℚ_[q.1.1]) • aux_sym_1686 q (τ ^ k) from rfl, smul_mulVec,
      (a.pow k).2 x i e, smul_smul, zpow_add₀ (aux_decl_244 q), mul_pow, mul_assoc, mul_comm (k : ℤ), _root_.zpow_mul]
    simp
end
theorem aux_le_lem_6194 (A aux_sym_6792 n : ℕ) : ∃ c, ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ aux_sym_6792 → j ≤ (3 * Z) ^ aux_sym_6792 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have aux_sym_619 : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c aux_sym_619 3).aux_sym_225 (j := 1) ⟨aux_sym_619, Z.cast_nonneg, (pow_one _).ge⟩).aux_sym_10535 aux_sym_6792
    ((Le.c aux_sym_619 A).aux_sym_225 ((t.aux_sym_6 a).aux_sym_2268 (t.aux_sym_6 b))).aux_sym_2268 ((Le.c aux_sym_619 n).aux_sym_6 d)⟩
variable {D : AuxStruct54}
theorem aux_sym_4578.aux_decl_255 {t θ N} (aux_sym_5344 : aux_sym_4578 D t θ N) {F : Type} [Field F] [CharZero F] {m : ℕ} (h0 : 0 < m) (v : aux_sym_3583 D.n F) :
    θ.map Rat.cast ^ m *ᵥ v = v ↔ ad D.L F (aux_decl_230 F (aux_sym_7755 t)) *ᵥ v = 0 := by
  have e : ((θ ^ m - 1).map Rat.cast : aux_sym_5046 D.n F) = θ.map Rat.cast ^ m - 1 :=
    (map_sub (Rat.castHom F).mapMatrix _ _).trans (by rw [map_pow, map_one]; rfl)
  have k : ∀ x, (θ ^ m - 1) *ᵥ x = 0 ↔ ad D.L ℚ (aux_sym_7755 t) *ᵥ x = 0 := fun x => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, (aux_sym_5344.2.2 m h0).2]
  rw [aux_eq_lem_9353, ← sub_eq_zero, show θ.map Rat.cast ^ m *ᵥ v - v = (θ ^ m - 1).map Rat.cast *ᵥ v by rw [e, sub_mulVec, one_mulVec]]
  exact ⟨aux_eq_zero_lem_1278 fun x => (k x).1, aux_eq_zero_lem_1278 fun x => (k x).2⟩
theorem aux_sym_4578.y {t θ N y} (aux_sym_5344 : aux_sym_4578 D t θ N) (aux_sym_6810 : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0) : AuxNs6498.aux_sym_79 θ y = y :=
  (pow_one (θ.map Rat.cast : aux_sym_5046 D.n ℝ) ▸ (aux_sym_5344.aux_decl_255 one_pos y).2 (by rw [aux_eq_lem_10312, neg_eq_zero]; exact aux_sym_6810) :)
theorem aux_sym_4578.aux_sym_352 (h_step_18688 : AuxNs5964.detNormAevalDef) {t θ N y} (aux_sym_5344 : aux_sym_4578 D t θ N) (hy : y ∈ D.X) (aux_sym_6810 : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0) {F : Type} [Field F]
    [CharZero F] {m : ℕ} (h0 : 0 < m) {A : aux_sym_5046 D.n F} (c : Commute A (θ.map Rat.cast)) : ∃ i ≤ D.n, ∀ k, 0 < k → ∀ v,
      (A * θ.map Rat.cast ^ (m * i)) ^ k *ᵥ v = v → ad D.L F (aux_decl_230 F (aux_sym_7755 t)) *ᵥ v = 0 ∧ A ^ k *ᵥ v = v := by
  have s : aux_sym_8373 (θ.map Rat.cast ^ m : aux_sym_5046 D.n F) := (aux_sym_8373.map (Rat.castHom F)
    (h_step_18688 D y hy θ aux_sym_5344.1.2.1.1 (aux_lem_25016 aux_sym_5344.1).2.1 (aux_sym_5344.y aux_sym_6810)).2.1).aux_decl_76 (pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i, a, b⟩ := aux_le_lem_4881 (c.pow_right m) (fun k aux_sym_5270 v e => by
    rw [sub_mulVec, one_mulVec, (aux_sym_5344.aux_decl_255 h0 v).2 ((aux_sym_5344.aux_decl_255 (Nat.mul_pos h0 aux_sym_5270) v).1 (by rwa [pow_mul])), sub_self]) fun v e => by
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at e ⊢
    simpa using s.aux_sym_105 1 (by simpa using e)
  refine ⟨i, a, fun k aux_sym_5270 v e => ?_⟩
  rw [pow_mul] at e
  have := b k aux_sym_5270 v e
  rw [((c.pow_right m).pow_right i).mul_pow, ← mulVec_mulVec, aux_lem_995 (aux_lem_995 this i)] at e
  exact ⟨(aux_sym_5344.aux_decl_255 h0 v).1 this, e⟩
theorem aux_sym_4578.aux_sym_35 {t θ N} (aux_sym_5344 : aux_sym_4578 D t θ N) {F : Type} [Field F] [CharZero F] {g : aux_sym_5046 D.n F} (a : Lie.AuxNs120 D.L g) {m : ℕ} (h0 : 0 < m)
    (c : Commute g (θ.map Rat.cast ^ m)) : g *ᵥ aux_decl_230 F (aux_sym_7755 t) = aux_decl_230 F (aux_sym_7755 t) := by
  refine aux_lem_11789 (det_ne_zero_lem_7 D.mem) a (aux_eq_lem_9353 (F := F) (aux_sym_7755 t) ▸ Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) ?_ c)
  have := Subalgebra.mem_map.2 ⟨_, (aux_sym_5344.2.2 m h0).1, (rfl : (Rat.castHom F).mapMatrix.toRatAlgHom _ = _)⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow] at this

theorem aux_sym_2337 (grp : auxDef_14198) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (rat : auxDef_4220) (aux_sym_6291 : auxDef_1768) (aux_sym_4127 : auxDef_5794) (keep : auxDef_6238) (aux_sym_4751 : auxDef_10135) (aux_sym_6360 : primeNormDef) (aux_sym_9269 : auxDef_12765)
    (h_step_18688 : AuxNs5964.detNormAevalDef) : AuxNs2517 := fun D C g aux_sym_10991 => by
  obtain ⟨cG, hG, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨aux_sym_2016, hI, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, rat⟩ := rat D C g aux_sym_10991
  obtain ⟨aux_sym_6792, -, aux_sym_6291⟩ := aux_sym_6291 D C g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_4127⟩ := aux_sym_4127 D C g aux_sym_10991
  obtain ⟨aux_sym_519, aux_sym_2926⟩ := aux_sym_2114 D.n
  obtain ⟨aux_sym_6317, aux_sym_9087⟩ := aux_le_lem_6194 (cG * aux_sym_519) aux_sym_6792 (aux_sym_2016 * D.n)
  refine ⟨cG + aux_sym_2016 + aux_sym_10146 + aux_sym_10046 + aux_sym_6792 + aux_sym_6327 + aux_sym_6317 + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 aux_sym_6587 ⟨U₀, a0, aux_sym_7269⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨h_step_33612, aux_sym_8977⟩ := aux_sym_9570 p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have aux_sym_838 : 3 < p := by omega
  have h_step_28931 := bs.2.2.2.1
  have u0 : (aux_sym_9261 D.L ℚ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  have lq : ∀ M, ∀ k ∈ aux_sym_8795 D p M, aux_sym_4879 ‖(q.1.1 : ℚ_[q.1.1])‖ (aux_sym_1686 q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {aux_sym_1686 q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ aux_sym_1686 q k *ᵥ z = z := fun M k m a => aux_sym_6360 D _ _ h2 (aux_lem_21868 (aux_sym_8977 k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := aux_sym_1686 q k⁻¹) (by rw [← map_mul, K.aux_eq_lem_4967 aux_sym_838 m.1, map_one])]
    exact aux_iff_lem_186.1 m.2.2 q i j⟩
  have aux_sym_5119 : ∀ M, ∀ k ∈ aux_sym_8795 D p M, aux_sym_4879 ‖(M : ℚ_[q.1.1])‖ (aux_sym_1686 q k - 1) := fun M k m => by
    have := aux_iff_lem_2030.1 (aux_sym_2605.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ h_step_28931 (aux_lem_22820 aux_sym_6587 q cg)
  obtain ⟨h, h', z, z', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_7269 a ((aux_sym_4127 p e eg (by omega) P b γ bs q).aux_decl_76 a1)
    fun x m => aux_mem_lem_1918 (aux_mem_lem_1917 (keep D C _ _ u U₀ m0 a0) aux_sym_6587 q) a1 _ (aux_mem_lem_205 m)
  have aux_sym_6909 : ∀ M N, AuxNs34 p M → ∀ θ ∈ aux_sym_2902 D p, aux_sym_22 P (P.aux_decl_212 θ) → AuxNs3969 N θ → ∀ τ ∈ e.aux_sym_6952, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ aux_sym_6792, ∃ j ≤ (M * N * p) ^ aux_sym_6792, i ≠ j ∧ ∃ κ ∈ aux_sym_8795 D p M, ∃ η ∈ e.aux_sym_6952, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ aux_sym_22 P (P.aux_decl_212 η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.aux_eq_lem_16587 aux_sym_838 (aux_mem_lem_2534 (sub m') i), Matrix.one_mul]
    obtain ⟨i, aux_sym_7635, j, aux_sym_7167, ne, κ, h_step_29649, h_step_17050, h_step_25330, h_step_31012, aux_sym_2271⟩ := aux_sym_6291 p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ aux_sym_6792 + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, aux_mem_lem_2534 (sub m') i,
        by rw [t i k]; exact aux_lem_25683 aux_sym_838 h_step_28931, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 aux_sym_7635, j, Finset.mem_range_succ_iff.1 aux_sym_7167, ne, κ, h_step_29649, _, h_step_17050, by rw [inv_pow'], h_step_25330, h_step_31012,
      ((r2 _ _).2 aux_sym_2271).1⟩
  have lv : ∀ m, AuxNs34 p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.aux_sym_10146 aux_sym_838).mul_left (K.aux_sym_1175 hp.out q m)⟩
  have aux_sym_10449 : ∀ x ∈ e.aux_sym_6952, ∀ k : ℕ, x ^ k ∈ e.aux_sym_6952 := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have aux_sym_1850 : ∀ τ ∈ e.aux_sym_6952, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.aux_eq_lem_16587 aux_sym_838 (aux_mem_lem_2534 (sub m) j)]
  have aux_sym_4572 : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, h_step_31902, (h_step_21510 : AuxNs2181 D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, h_step_36518, aux_sym_2418⟩ := AuxNs3573.aux_decl_210 z
    obtain ⟨r, aux_sym_6612, aux_sym_1028⟩ := aux_lt_lem_1093 P₀
    obtain ⟨s, s0, bs'⟩ := aux_lt_lem_1093 P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have aux_sym_10648 : ∀ k ∈ aux_sym_8795 D p (3 * q.1.1 ^ (m + 1)), aux_sym_4879 ‖(q.1.1 : ℚ_[q.1.1])‖ (aux_sym_4629 (aux_lem_13553 h_step_36518).2 (aux_lem_13553 h_step_36518).1 (aux_sym_1686 q k) - 1) := fun k f => by
      rw [eq_of_ring_hom_lem_323]
      refine fun i j => ((bs'.mul (fun i j => (aux_sym_5119 _ k f i j).trans (aux_sym_7175 q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul aux_sym_1028
        (by positivity) aux_sym_6612.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, h_step_29649, η, h_step_17050, h_step_25330, h_step_31012, -, aux_sym_2271⟩ := aux_sym_6909 _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [aux_eq_lem_9541]; exact (r1 P bs.aux_decl_7).1)
      (aux_lem_9142 one_pos) τ h_step_31902 (h_step_21510.aux_lem_290 z (aux_sym_8977 γ h_step_28931.1).1 ((a2 h).1 (by rw [aux_eq_lem_10312, aux_sym_8407, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * aux_sym_1686 q (τ⁻¹ ^ j) * (aux_sym_1686 q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, aux_sym_1850 τ h_step_31902, map_one, Matrix.one_mul, (aux_lem_13553 h_step_36518).2]
    have e2 : aux_sym_4629 e1 (mul_eq_one_comm.1 e1) (aux_sym_1686 q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        aux_sym_4629 (aux_lem_13553 h_step_36518).2 (aux_lem_13553 h_step_36518).1 (aux_sym_1686 q κ) := by
      simp only [aux_sym_4629, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (aux_lem_13553 h_step_36518).2, Matrix.mul_assoc _ P₀, ← aux_eq_lem_11761 fun a =>
        (((h_step_21510.aux_decl_130 (K.aux_eq_lem_16587 aux_sym_838 (sub h_step_31902))).pow j).mul (h_step_21510.pow i)).2 _ _ (aux_sym_2418 a), h_step_25330]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (aux_lem_13553 h_step_36518).1, Matrix.one_mul, ← Matrix.mul_assoc _ (aux_sym_1686 q (τ ^ j)), ← map_mul, aux_sym_1850 τ h_step_31902, map_one,
        Matrix.one_mul]
    refine ⟨η, h_step_17050, aux_sym_2271, h_step_31012, fun k aux_sym_5270 => aux_sym_9269 D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * aux_sym_1686 q (τ⁻¹ ^ j))) h
      (h_step_33612 _ (aux_sym_10449 η h_step_17050 k) q) (AuxNs3573.aux_sym_9323 z) aux_sym_6691 ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), aux_eq_lem_11761 aux_sym_2418, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : aux_sym_5046 D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (aux_sym_10648 κ h_step_29649) (aux_sym_10648 _ (K.aux_lem_17792 aux_sym_838 h_step_29649)) (by
        rw [← map_mul, ← map_mul, K.aux_eq_lem_16587 aux_sym_838 h_step_29649.1, map_one, map_one]) aux_sym_5270 (j := D.n) (v := (P₀⁻¹ * aux_sym_1686 q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, eq_of_ring_hom_lem_323, ← map_pow, show aux_sym_4629 e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (aux_sym_1686 q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (aux_sym_1686 q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 h_step_36518).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (aux_sym_4572 ne)), one_mul] at this
  · intro t θ N cN aux_sym_5344 aux_sym_6810 aux_sym_5923
    obtain ⟨h, z, hb, h_step_30896⟩ := aux_sym_2926 D.L _ h' u0 z'
    have aux_sym_7089 : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ aux_sym_1686 q γ *ᵥ x = x := fun x => ((h_step_30896 x).symm.trans (aux_sym_5404 x).symm).trans (a2 x)
    obtain ⟨τ, h_step_31902, (h_step_21510 : AuxNs2181 D.L q cG h τ)⟩ := tau q h z
    have h_step_5878 := h_step_21510.aux_decl_130 (K.aux_eq_lem_16587 aux_sym_838 (sub h_step_31902))
    have h_step_51582 := eq_of_prime_lem_4 hp.out aux_sym_838 aux_sym_6587 (aux_sym_4751 D C _ _ u m0 t aux_sym_6810)
    have h_step_50156 : aux_sym_4055 p θ ∈ aux_sym_2902 D p := K.aux_mem_lem_2260 aux_sym_5344.1
    have h_step_17671 : aux_sym_1686 q (aux_sym_4055 p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : aux_sym_5046 D.n ℚ_[q.1.1]) ▸ (aux_sym_5344.aux_decl_255 one_pos h).2 (by
      rw [aux_eq_lem_10312, (aux_sym_7089 _).2 (aux_iff_lem_1801.1 h_step_51582 q), neg_zero]) :)
    have h_step_33397 : ∀ i : ℕ, aux_sym_22 P (P.aux_decl_212 (aux_sym_4055 p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, aux_eq_lem_9541]; exact (r1 P bs.aux_decl_7).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * AuxNs6498.aux_decl_38 θ⁻¹⟩ (.inr ⟨N, cN, θ, aux_sym_5344.1, (aux_sym_5344.y aux_sym_6810).symm,
          by simp [aux_sym_3628.aux_decl_212, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, K.aux_eq_lem_14076 aux_sym_5344.1, aux_eq_lem_8533, Matrix.mul_one]; rfl⟩)).aux_sym_288 P.E
    have h_step_47288 := h_step_21510.aux_lem_290 z (aux_sym_8977 γ h_step_28931.1).1 ((aux_sym_7089 h).1 (aux_sym_6513 h))
    have h_step_45086 := h_step_21510.aux_lem_290 z (aux_sym_8977 _ h_step_50156).1 h_step_17671
    have h_step_53478 : AuxNs3969 N (aux_sym_4055 p θ) := aux_lem_13406 (aux_lem_25016 aux_sym_5344.1)
    obtain ⟨i, aux_sym_7635, j, aux_sym_7167, ne, κ, h_step_29649, η, h_step_17050, h_step_25330, h_step_31012, aux_sym_2271, h_step_24046⟩ := aux_sym_6909 _ N (lv 1) _ h_step_50156 (pow_one (aux_sym_4055 p θ) ▸ h_step_33397 1) h_step_53478 τ h_step_31902 h_step_47288 h_step_45086
    have h_step_16720 : Commute κ γ := by
      have := (((aux_sym_7539 (gi.2 _ h_step_31902).1 h_step_47288).pow_left i).mul_left h_step_31012).mul_left (h_step_47288.pow_left j)
      rwa [h_step_25330, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_1850 τ h_step_31902, Matrix.mul_one, ← Matrix.mul_assoc, aux_sym_1850 τ h_step_31902, Matrix.one_mul] at this
    have h_step_32703 := (aux_sym_8977 κ h_step_29649.1).1
    have h_step_18867 : aux_sym_1686 q κ *ᵥ h = h := by
      obtain ⟨x, -, aux_sym_9368⟩ := lq _ κ h_step_29649 fun i j => (aux_sym_5119 _ κ h_step_29649 i j).trans (aux_sym_7175 q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (aux_sym_9368 a).2 (aux_lem_11789 u0 (aux_lem_21868 h_step_32703 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (h_step_16720.map (aux_sym_1686 q))))
      exact (aux_sym_9368 h).1 (by rw [aux_eq_lem_10312, (h_step_30896 x).1 ((aux_sym_5404 x).1 (by rw [aux_eq_lem_10312, this, neg_zero])), neg_zero])
    have T := (h_step_5878.pow j).mul (h_step_21510.pow i)
    have h_step_49133 : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [h_step_25330, ← ((h_step_5878.pow j).aux_lem_290 z ⟨((gi.2 _ (aux_sym_10449 τ h_step_31902 i)).1).mul h_step_32703.1, aux_sym_10576.mul (aux_sym_8977 _ (aux_mem_lem_2534 (sub h_step_31902) i)).1.2 h_step_32703.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, h_step_18867, (h_step_21510.pow i).2 h 0 (by simp [aux_sym_6513])]; simp)).eq, Matrix.mul_assoc]
    have h_step_39002 := T.aux_lem_290 z h_step_32703 h_step_18867
    have h_step_965 : κ ∈ aux_sym_8795 D p 3 := ⟨h_step_29649.1, fun i j q' => (h_step_29649.2.1 i j q').trans (aux_sym_7175 q' (dvd_mul_right _ _)), h_step_29649.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.aux_decl_7.1
    obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_5344.aux_sym_352 h_step_18688 hy aux_sym_6810 hI (aux_sym_2271.map (aux_sym_1686 q))
    have h_step_23483 : aux_sym_4055 p θ ^ (aux_sym_2016 * k) ∈ e.aux_sym_6952 := pow_mul (aux_sym_4055 p θ) aux_sym_2016 k ▸ aux_sym_10449 _ (aux_sym_8977 _ h_step_50156).2 k
    have h_step_52419 := (gi.2 _ h_step_17050).2.2 _ h_step_23483
    have aux_sym_3759 : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos aux_sym_5344.1.1
    have aux_sym_3308 : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, aux_sym_1686 q η ^ m *ᵥ v = v → aux_sym_1686 q γ *ᵥ v = v := fun m m1 v f => by
      have h_step_51675 := aux_lem_21868 (aux_sym_8977 _ (aux_mem_lem_2534 (sub h_step_17050) m)).1 q
      have h_step_50120 : aux_sym_1686 q (η ^ m) *ᵥ h = h := map_pow (aux_sym_1686 q) η m ▸ aux_lem_995 (by
        rw [h_step_49133, map_mul, ← mulVec_mulVec, h_step_18867, T.2 h 0 (by simp [aux_sym_6513])]; simp) m
      refine (aux_sym_7089 v).1 (z.aux_decl_255 (W := LinearMap.eqLocus (aux_sym_1686 q (η ^ m)).mulVecLin .id) (fun v (f : aux_sym_1686 q (η ^ m) *ᵥ v = v) =>
        (aux_sym_10576.aux_sym_1028 h_step_51675.2 h v).trans (by rw [h_step_50120, f]; rfl)) (fun l aux_sym_7933 v (f : aux_sym_1686 q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (aux_sym_1686 q) η m ▸ f :))
      replace f := congrArg norm f
      rw [h_step_49133, h_step_39002.eq, h_step_39002.symm.mul_pow, map_mul, ← mulVec_mulVec, aux_sym_4879.aux_sym_369 (aux_iff_lem_2030.1 ((aux_lem_12701 h_step_965 q).1.pow m))
        (aux_iff_lem_2030.1 ((aux_lem_12701 h_step_965 q).2.pow m)) (by rw [← map_mul, aux_sym_1850 κ (aux_mem_lem_2506 h_step_965), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (aux_sym_4572 ne)) aux_sym_7933 f
    refine ⟨_, h_step_52419, ((r2 _ _).2 (h_step_33397 _)).2.1 _ (.inl (aux_eq_lem_12382 (P := P) _ _ ▸ ((r2 _ _).2 h_step_24046).2.2 _ (sub h_step_23483))),
      h_step_31012.mul_left (Commute.pow_left (aux_eq_lem_14660 aux_sym_5344.2.1 (aux_sym_8977 γ h_step_28931.1).1 h_step_51582).symm _), fun m m1 v v' f f' => ?_,
      aux_iff_lem_1801.2 fun q' => aux_sym_5344.aux_sym_35 (aux_lem_21868 (aux_sym_8977 _ (sub h_step_52419)).1 q') one_pos (pow_one (θ.map Rat.cast : aux_sym_5046 D.n ℚ_[q'.1.1]) |>.symm ▸
        (aux_sym_2271.mul_left ((Commute.refl _).pow_left _)).map (aux_sym_1686 q')), ?_, ?_⟩
    · have t : ∀ v, aux_sym_1686 q ((η * aux_sym_4055 p θ ^ (aux_sym_2016 * k)) ^ m) *ᵥ v = v → _ := fun v f => aux_sym_5555 m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact eq_zero_of_prime_lem_13 q aux_sym_6587 aux_sym_5923 (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((h_step_49133 ▸ (T.aux_sym_5536 z (A := cG * aux_sym_519 * (i + j)) fun l x x0 o => ?_).mul (aux_lem_25683 aux_sym_838 h_step_965).aux_sym_5536 h_step_39002).mul (h_step_53478.pow _).aux_sym_5536
        (aux_sym_2271.pow_right _)).aux_sym_148 (aux_sym_3308 _ _ _ ?_) (pow_pos aux_sym_3759 _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at aux_sym_7635 aux_sym_7167
        exact_mod_cast (aux_sym_9087 _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ aux_sym_5344.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          aux_sym_7635 aux_sym_7167 (Nat.mul_le_mul_left _ aux_sym_5336)).up (j := cG + aux_sym_2016 + aux_sym_10146 + aux_sym_10046 + aux_sym_6792 + aux_sym_6327 + aux_sym_6317 + 3) (by omega)
    · obtain ⟨m, d⟩ := T.aux_exists_lem_45 (K.aux_eq_lem_4967 aux_sym_838 (K.aux_mem_lem_2510 (aux_mem_lem_2534 (K.aux_eq_lem_11680 aux_sym_838 (sub h_step_31902)).2 j) (aux_mem_lem_2534 (sub h_step_31902) i)))
      exact ⟨_, ((h_step_49133 ▸ d.mul (aux_lem_25683 aux_sym_838 h_step_965)).mul (h_step_53478.pow _)).aux_sym_148 (aux_sym_3308 _ _ _ le_rfl) (pow_pos aux_sym_3759 _)⟩

end aux_sym_6671.aux_sym_4504

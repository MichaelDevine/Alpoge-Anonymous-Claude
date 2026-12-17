import Proofs.NumberField.NumberFieldMvpolyMatrix
import Proofs.MvPolynomial.MvpolyPolyMatrix60
import Proofs.NumberField.NumberFieldPlaceValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}
open AuxNs (aux_sym_7787)

def AuxStruct26 (f : aux_sym_328 K N e) : Set (auxDef_270 K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.aux_sym_47^[n] x = c • f.aux_sym_47^[m] x}
section
variable {f : aux_sym_328 K N e}
theorem aux_mem_lem_1070 (n : ℕ) : ∀ x ∈ AuxStruct26 f, (f.aux_decl_214 n).aux_sym_47 x ∈ AuxStruct26 f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨aux_sym_328.aux_ne_zero_lem_1096 _ a, i, j, c ^ e ^ n, b, by
    rw [aux_sym_328.aux_eq_lem_807, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← aux_sym_328.aux_eq_lem_807, aux_sym_328.aux_eq_lem_12521, aux_sym_328.aux_eq_lem_807]⟩
theorem aux_lem_26210 (n : ℕ) : (f.aux_decl_214 n).AuxNs8 (AuxStruct26 f) (AuxStruct26 f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact aux_mem_lem_1070 n x a⟩
theorem aux_lem_6343 : f.AuxNs8 (AuxStruct26 f) (AuxStruct26 f) := fun x a => by simpa [aux_sym_328.aux_eq_lem_807] using aux_lem_26210 1 x a
theorem aux_lem_23029 {c : K} (h : c ≠ 0) : ∀ x ∈ AuxStruct26 f, c • x ∈ AuxStruct26 f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← aux_sym_328.aux_eq_lem_807] at d ⊢
    rw [aux_sym_328.aux_eq_lem_12521, aux_sym_328.aux_eq_lem_12521, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem aux_eq_lem_1100 (u : GL (Fin (N + 1)) K) : AuxStruct26 (f.conj u u) = (u.1 *ᵥ ·) '' AuxStruct26 f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.aux_eq_lem_13278 u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [AuxStruct26, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem aux_sym_10349.aux_sym_378 {p : auxDef_270 K N → Prop} (h : aux_sym_10349 k X p) (u : GL (Fin (N + 1)) K) :
    aux_sym_10349 k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (aux_sym_328.aux_sym_378 u⁻¹).aux_ne_zero_lem_431 one_pos n, a.aeval _ (aux_sym_328.aux_sym_378 u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_12787, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem aux_lem_285 (h : f.AuxNs8 X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → AuxNs223 L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : aux_sym_10349 k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : AuxStruct27 (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (aux_iff_lem_112.1 ((aux_lem_20866 s).2 (g.aux_lem_4 (o.aux_decl_400 (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.aux_sym_47 x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', eval_eq_lem_132, ← eval_lem (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (eval_eq_of_mvpoly_lem_5 _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.aux_sym_47 x i) := fun i => by
    rw [eval_eq_lem_132, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, eval_lem ((f.hom i).map s'), eval_eq_of_mvpoly_lem_5]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.aux_sym_138 {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : auxDef_270 K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_328.aux_eq_lem_12787 u x ▸ (aux_sym_328.aux_sym_378 u).aux_ne_zero_lem_1096 x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.aux_decl_414 _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem aux_lem_26164 (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.aux_sym_47 z) + C) : AuxNs1402 C (AuxStruct26 f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.aux_sym_47^[n] x ≠ 0 := fun n => aux_sym_328.aux_eq_lem_807 f n x ▸ aux_sym_328.aux_ne_zero_lem_1096 _ a
  have s : ∀ n, C < ht (f.aux_sym_47^[n] x) → ht (f.aux_sym_47^[n] x) < ht (f.aux_sym_47^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.aux_sym_47^[n] x) from aux_le_lem_8466 _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (aux_eq_lem_6960 _ fun w => z j (by rw [d, w, zero_smul]))
theorem aux_lem_12510 (e2 : 2 ≤ e) : ∃ U : ℕ, AuxNs1402 U (AuxStruct26 f) := by
  obtain ⟨C, h⟩ := AuxNs.eval_le_of_mvpoly_aeval_lem f.F e f.hom f.aux_sym_5360
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, aux_lem_26164 e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (aux_sym_295 K).le
theorem aux_sym_50 (e2 : 2 ≤ e) {V : ℝ} (o : aux_sym_10349 k (AuxStruct26 f) fun x => ht x ≤ V)
    (g : AuxStruct27 (2 * (aux_sym_10004.X.aux_sym_9404 N e + e) + (k + e * k)) (AuxStruct26 f)) : AuxNs1402 (aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e) * (V + 1)) (AuxStruct26 f) :=
  aux_lem_26164 e2 fun _ => le_of_mvpoly_ideal_lem_8 (Y := {x ∈ AuxStruct26 f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := aux_sym_10004.X.aux_sym_7111 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.aux_lem_4 (o.aux_decl_400 (aux_lem_6343.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem aux_lem_6592 : auxDef_10538 := by
  intro arch ⟨L, k, c, desc⟩ lin aux_sym_7269 δ aux_sym_2499
  obtain ⟨aux_sym_10311, arch⟩ := arch 2 one_le_two
  obtain ⟨aux_sym_9065, κ, lin⟩ := lin δ aux_sym_2499
  obtain ⟨C, hC⟩ : ∃ C, C = aux_sym_2745 2 (aux_sym_10004.X.aux_sym_9404 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, aux_sym_7269⟩ := aux_sym_7269 (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, aux_sym_7269⟩ := aux_sym_7269 (δ ^ t) (Nat.lt_pow_self aux_sym_2499).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + aux_sym_10311 + aux_sym_9065 + κ + 2 * δ ^ t + 2 * (aux_sym_10004.X.aux_sym_9404 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * aux_sym_10311) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ AuxStruct27 ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (AuxStruct26 f₀.aux_decl_92) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), AuxNs1402 U ((u.1 *ᵥ ·) '' AuxStruct26 f₀.aux_decl_92) :=
    (aux_lem_12510 aux_sym_2499).imp fun U h => ⟨1, aux_eq_lem_1100 (f := f₀.aux_decl_92) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have aux_sym_6281 : ∀ (u v : GL (Fin 3) K) (V : ℕ), AuxNs1402 V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' AuxStruct26 f₀.aux_decl_92))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.aux_sym_378 u₀
  generalize Nat.find ex = U at lo aux_sym_6281
  rw [← aux_eq_lem_1100] at lo aux_sym_6281 g
  generalize f₀.aux_decl_92.conj u₀ u₀ = f at lo aux_sym_6281 g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self aux_sym_2499 _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have aux_sym_10461 : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : aux_sym_328 K 2 (δ ^ a), F.AuxNs8 (AuxStruct26 f) (AuxStruct26 f) := ⟨_, aux_lem_26210 a⟩
  have F' : ∃ F : aux_sym_328 K 2 ((δ ^ a) ^ (k + 2)), F.AuxNs8 (AuxStruct26 f) (AuxStruct26 f) := pow_mul δ a _ ▸ ⟨_, aux_lem_26210 _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have aux_sym_4170 : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → AuxStruct27 n (AuxStruct26 f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : AuxNs1402 (W ^ (k + 1) : ℕ) (AuxStruct26 f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ aux_sym_4170)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le aux_sym_10311 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right aux_sym_4170 (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have aux_sym_838 := up 4 (k + 1 + 1) (by omega)
  have aux_sym_2364 := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right aux_sym_4170 (show _ ≤ E by omega))
  obtain ⟨aux_sym_4578, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => AuxStruct26 f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.aux_sym_5360⟩).resolve_left (not_not.2 (g _ ((le aux_sym_9065 κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* aux_sym_7787) × (K →+* aux_sym_7787) // aux_sym_4578 p.1 p.2}, ∃ A : GL (Fin 3) aux_sym_7787,
      aux_sym_10349 (W ^ k) (AuxStruct26 f) fun x => ∃ c : aux_sym_7787, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, aux_sym_1112, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact aux_lem_285 aux_lem_6343 (by omega) _ _ aux_sym_1112 o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, aux_sym_6612, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← aux_sym_328.aux_eq_lem_12787]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero aux_sym_6612
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have aux_sym_9003 := (aux_sym_10349.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := aux_lem_5061 ((g _ (by omega)).aux_lem_4 aux_sym_9003)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* aux_sym_7787) × (K →+* aux_sym_7787) // aux_sym_4578 p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have aux_sym_6212 : aux_sym_10349 (W ^ (k + 1)) (AuxStruct26 (f.conj u u)) fun x => ∃ (c : K) (y : auxDef_270 K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (aux_sym_9003.aux_sym_378 u).mono le_rfl (aux_eq_lem_1100 u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.aux_sym_138 _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have aux_sym_4540 : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : AuxNs1402 (325 * U) (AuxStruct26 (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (aux_eq_lem_1100 u).le y
    have := aux_le_lem_5898 fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).aux_sym_378 u
  replace aux_sym_6281 := aux_sym_6281 u
  rw [← aux_eq_lem_1100] at g aux_sym_6281
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at aux_sym_6212
  have aux_sym_4684 : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, aux_sym_6612, hΦ⟩ := (f'.aux_decl_214 t).aux_sym_188 ι (X := {y | ∃ (c : K) (z : auxDef_270 K₁ 2), (f'.aux_decl_214 t).aux_sym_47 (ι ∘ y) = c • ι ∘ z})
    ((aux_lem_20866 ι).1 (((g _ (by omega)).aux_lem_4 (aux_sym_6212.aux_decl_400 ((aux_lem_26210 t).pull (by positivity) aux_sym_6212))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [aux_sym_328.aux_eq_lem_12521, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : AuxNs1402 (325 * U) {y | ι ∘ y ∈ AuxStruct26 f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (of_ring_hom_lem_126 ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, aux_sym_8244⟩ := aux_sym_7269 K₁ Φ _ _ _ (by
      have aux_sym_5737 : (0 : ℝ) < W := by exact_mod_cast aux_sym_4170
      have aux_sym_1323 : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have aux_sym_1492 : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have aux_sym_4257 : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have aux_sym_9620 : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right aux_sym_1323 (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right aux_sym_4257 (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) aux_sym_5737.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ AuxStruct26 f'
      convert aux_lem_23029 aux_sym_6612 _ (aux_mem_lem_1070 t _ h) using 1
      rw [one_smul]
      exact funext fun i => (eval_eq_of_mvpoly_lem_5 _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have aux_sym_2337 : aux_sym_10349 (W ^ (k + 1 + 1)) (AuxStruct26 (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((aux_sym_6212.aux_decl_400 (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).aux_sym_378 (v.map ι)).mono (by omega) (aux_eq_lem_1100 _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [eval_lem (g1.map ι), eval_eq_of_mvpoly_lem_5] at z
      rw [mulVec_smul, aux_sym_8026, aux_eq_lem_6960 _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), of_ring_hom_lem_126]
      exact aux_sym_8244 y (inv_smul_smul₀ c0 (ι ∘ y) ▸ aux_lem_23029 (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := aux_sym_50 aux_sym_2499 aux_sym_2337 (aux_eq_lem_1100 (f := f') (v.map ι) ▸ (g _ (by omega)).aux_sym_378 _)
  rw [aux_eq_lem_1100, ← hC] at this
  have := aux_sym_6281 _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem aux_lem_25255 : auxDef_1749 := by
  intro aux_sym_1860 ch sl δ aux_sym_2499
  obtain ⟨c₁, κ, aux_sym_1860⟩ := aux_sym_1860 δ aux_sym_2499
  obtain ⟨q, c₂, ch⟩ := ch δ aux_sym_2499
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := aux_sym_1860 K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end aux_sym_10004

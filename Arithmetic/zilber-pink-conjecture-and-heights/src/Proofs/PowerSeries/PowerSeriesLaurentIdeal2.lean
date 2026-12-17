import Proofs.Submodule.SubmoduleIdealCoeffIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_7689
open MvPowerSeries

theorem of_ideal_prime_lem_13 {B : Type} [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) {p m : ℕ} (hp : p.Prime) (d : z ∣ p)
    (c : ¬ p ∣ m) : IsUnit (m : B) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)).intCast (R := B)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (aux_lem_11522 h (x := b * m) isUnit_one (by rw [← e, sub_add_cancel_right, dvd_neg]; exact d.mul_left a))
variable {p : ℕ} {e : Loc p}
theorem aux_iff_lem_436 (wt : auxDef_6781) (c : e.W) : ¬ IsUnit c ↔ (p : e.W) ∣ c := by
  obtain ⟨-, h, q⟩ := (wt.2 p e).1
  rw [show (⟨e.ϖ.1, h⟩ : e.W) = p from Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)] at q
  rw [← Ideal.mem_span_singleton, ← q]; rfl
theorem aux_sym_4892 (wt : auxDef_6781) (c : e.W) (h : ¬ (p : e.W) ∣ c) : IsUnit c := not_not.1 (mt (aux_iff_lem_436 wt c).1 h)
variable (r : aux_sym_7723 e) {d j : ℕ} {y : r.O}
def aux_sym_10153 (d : ℕ) : r.O := p * r.τ⁻¹.1 ^ d
theorem aux_sym_7526 (d k : ℕ) : aux_sym_10153 r (d + k) * r.τ.1 ^ k = aux_sym_10153 r d := by
  rw [aux_sym_10153, aux_sym_10153, pow_add, mul_assoc, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem up (d : ℕ) : aux_sym_10153 r d * r.τ.1 ^ d = p := by rw [aux_sym_10153, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem aux_sym_5344 (d : ℕ) : ∃ θ : aux_sym_4890 1 (aux_sym_4890 1 e.W) →+* r.O, (∀ s F, θ (C s + X 0 * F) = r.ι s + aux_sym_10153 r d * θ F) ∧ r.A d = θ.range :=
  let ⟨θ, a, b, c⟩ := r.mem d; ⟨θ, fun s F => by rw [map_add, map_mul, b, ← a]; rfl, c⟩
theorem aux_sym_6811 (d : ℕ) (s) : r.ι s ∈ r.A d := let ⟨_, a, b⟩ := aux_sym_5344 r d; b ▸ ⟨_, (a s 0).trans (by simp)⟩
theorem aux_sym_9707 (d : ℕ) : aux_sym_10153 r d ∈ r.A d := let ⟨_, a, b⟩ := aux_sym_5344 r d; b ▸ ⟨_, (a 0 1).trans (by simp)⟩
theorem aux_sym_6289 (d k : ℕ) : r.τ.1 ^ k ∈ r.A d := pow_mem (r.aux_sym_9569.2.2 ▸ aux_sym_6811 r d _) k
theorem aux_sym_249 (h : y ∈ r.A d) : ∃ s, ∃ y' ∈ r.A d, y = r.ι s + aux_sym_10153 r d * y' := by
  obtain ⟨θ, a, b⟩ := aux_sym_5344 r d
  rw [b] at h ⊢
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', q⟩ := aux_lem_23334 F
  exact ⟨_, _, ⟨F', rfl⟩, (congrArg θ q).trans (a _ _)⟩
theorem aux_sym_5831 (T : Set r.O) (h : ∀ y ∈ T, ∃ s, ∃ y' ∈ T, y = r.ι s + aux_sym_10153 r d * y') (m : y ∈ T) : y ∈ r.A d := by
  obtain ⟨θ, a, b⟩ := aux_sym_5344 r d
  choose s n hn q using h
  let aux_sym_8270 : T → T := fun y => ⟨n y y.2, hn y y.2⟩
  let F : T → aux_sym_4890 1 (aux_sym_4890 1 e.W) := fun y m => s _ (aux_sym_8270^[m 0] y).2
  have cf : ∀ y k, coeff (Finsupp.single 0 k) (F y) = s _ (aux_sym_8270^[k] y).2 := fun y k =>
    congrArg (fun k => s _ (aux_sym_8270^[k] y).2) (Finsupp.single_eq_same (a := (0 : Fin 1)) (b := k))
  have aux_sym_8653 : ∀ y, F y = C (s _ y.2) + X 0 * F (aux_sym_8270 y) := fun y => MvPowerSeries.ext fun m => by
    rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m, cf]
    rcases m 0 with _ | k
    · simp
    · rw [shift, cf]; rfl
  exact b ▸ ⟨F ⟨y, m⟩, (sub_eq_zero.1 (aux_sym_6847 r.aux_sym_3807.1.2 (fun y : T => y.1 - θ (F y)) (fun y => ⟨r.τ⁻¹.1 ^ d, aux_sym_8270 y, by
    have := q _ y.2
    rw [aux_sym_8653 y, a]
    linear_combination (norm := (rw [aux_sym_10153]; ring1)) this⟩) ⟨y, m⟩)).symm⟩
theorem mono : Monotone r.A := fun d d' l y => aux_sym_5831 r (r.A d) fun y h => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, y', a, b⟩ := aux_sym_249 r h
  exact ⟨s, _, mul_mem (aux_sym_6289 r d k) a, by rw [← mul_assoc, aux_sym_7526, b]⟩
include r in
theorem aux_decl (aux_sym_6886 : powerSeriesIdealRingHomDef) (B : Type) [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) (f : aux_sym_4890 1 e.W →+* B) :
    ∃ g : aux_sym_4890 1 (aux_sym_4890 1 e.W) →+* B, ∀ s F, g (C s + X 0 * F) = f s + z * g F := by
  have a := aux_sym_6886 p 1 e.W e.ringHomDef_149 e.v.hp.1 r.aux_sym_9569.1.1 r.aux_sym_9569.1.2.1
  obtain ⟨g, ⟨b, c⟩, -⟩ := (aux_sym_6886 p 1 _ r.φ₁ e.v.hp.1 a.2.2.1 (a.2.1 _ r.aux_sym_9569.1)).2.2.2.2.1 B _ h f (fun _ => z)
    fun _ => Ideal.mem_span_singleton_self z
  exact ⟨g, fun s F => by rw [map_add, map_mul, c, ← b]; rfl⟩
theorem aux_sym_2105 (aux_sym_6886 : powerSeriesIdealRingHomDef) (h : y ∈ r.A 0) : ∃ s, y = r.ι s := by
  obtain ⟨θ, a, b⟩ := aux_sym_5344 r 0
  obtain ⟨g, c⟩ := aux_decl r aux_sym_6886 _ (aux_sym_6886 p 1 e.W e.ringHomDef_149 e.v.hp.1 r.aux_sym_9569.1.1 r.aux_sym_9569.1.2.1).2.2.1.2 (RingHom.id _)
  obtain ⟨F, rfl⟩ := b.le h
  refine ⟨g F, sub_eq_zero.1 (aux_sym_6847 r.aux_sym_3807.1.2 (fun F => θ F - r.ι (g F)) (fun F => ?_) F)⟩
  obtain ⟨F', q⟩ := aux_lem_23334 F
  exact ⟨1, F', by rw [q, a, c, map_add, map_mul, map_natCast, aux_sym_10153, RingHom.id_apply]; ring⟩
theorem aux_sym_10311 (d : ℕ) : IsAdicComplete (Ideal.span {(⟨aux_sym_10153 r d, aux_sym_9707 r d⟩ : r.A d)}) (r.A d) where
  haus' x h := Subtype.ext (aux_lem_465 r.aux_sym_3807.1.2 fun n => (pow_dvd_pow_of_dvd (Dvd.intro _ rfl : (p : r.O) ∣ aux_sym_10153 r d) n).trans (by
    simpa using map_dvd (r.A d).subtype ((aux_lem_2476 n x 0).1 (h n))))
  toIsPrecomplete := by
    obtain ⟨θ, -, a, b⟩ := r.mem d
    letI := (θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩).toAlgebra
    have sj : Function.Surjective (Algebra.linearMap (aux_sym_4890 1 (aux_sym_4890 1 e.W)) (r.A d)) := fun y => (b.le y.2).imp fun _ => Subtype.ext
    have := (IsPrecomplete.map_algebraMap_iff (S := r.A d)).2 ((AdicCompletion.of_surjective_iff (M := r.A d)
      (I := Ideal.span (Set.range (X : _ → aux_sym_4890 1 (aux_sym_4890 1 e.W))))).1 fun x => by
        obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective _ sj x
        obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ x
        exact ⟨_, rfl⟩)
    rwa [Set.range_unique, Ideal.map_span, Set.image_singleton, show algebraMap _ (r.A d) (X default) = ⟨aux_sym_10153 r d, aux_sym_9707 r d⟩ from
      Subtype.ext a] at this
theorem aux_sym_7042 (h : ¬ (p : r.O) ∣ y) : IsUnit y := by
  obtain ⟨z, i, a, b⟩ := r.aux_sym_3807.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (aux_lem_11522 r.aux_sym_3807.1.2 (x := z * y) isUnit_one (by
    rw [← b, sub_add_cancel_left, dvd_neg]; exact Ideal.mem_span_singleton.1 a))
theorem aux_sym_344 (h : IsUnit y) : ¬ (p : r.O) ∣ y := fun d =>
  r.aux_sym_3807.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.2 d) h)
theorem aux_sym_111 (h : y ≠ 0) : ∃ a v, y = (p : r.O) ^ a * v ∧ ¬ (p : r.O) ∣ v :=
  ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (by_contra fun n => h (aux_lem_465 r.aux_sym_3807.1.2 (FiniteMultiplicity.not_iff_forall.1 n)))⟩
theorem aux_decl_305 (h : y ≠ 0) : IsRegular y := let ⟨a, _, b, c⟩ := aux_sym_111 r h; b ▸ (r.aux_sym_3807.1.1.pow a).mul (aux_sym_7042 r c).isRegular
theorem aux_sym_94 : IsDomain r.O :=
  have : Nontrivial r.O := ⟨1, 0, fun q => aux_sym_344 r isUnit_one (q ▸ dvd_zero _)⟩
  have : NoZeroDivisors r.O := ⟨fun {a b} q => or_iff_not_imp_left.2 fun n => (aux_decl_305 r n).left (q.trans (mul_zero a).symm)⟩
  NoZeroDivisors.to_isDomain _
theorem aux_sym_8438 : CharZero r.O := charZero_of_inj_zero fun n q => by_contra fun n0 => by
  have := aux_sym_94 r
  obtain ⟨k, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p e.v.hp.1.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at q
  exact ((r.aux_sym_3807.1.1.pow k).mul (of_ideal_prime_lem_13 r.aux_sym_3807.1.2 e.v.hp.1 dvd_rfl c).isRegular).ne_zero q
theorem aux_sym_308 (y : r.O) : ∃ j s, (p : r.O) ∣ r.τ.1 ^ j * y - r.ι s := by
  obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField e.W)) (r.ρ y)
  exact ⟨j, (r.res.2.2.2 _).1 ⟨f, q.symm.trans (by
    rw [map_mul, map_pow, r.res.2.2.1, ← HahnSeries.ofPowerSeries_X, mul_comm]; rfl)⟩⟩
theorem aux_decl_279 {s z} (h : r.ι s = p * z) : ∃ s', z = r.ι s' := by
  obtain ⟨s', rfl⟩ := r.aux_sym_3807.2.2.2 s ⟨z, h⟩
  exact ⟨s', (r.aux_sym_3807.1.1.left (by simpa only [map_mul, map_natCast] using h)).symm⟩
theorem aux_decl_215 {v : aux_sym_4890 1 e.W} (h : IsUnit v) (m : y ∈ r.A d) : ∃ w : (r.A d)ˣ, w.1.1 = r.ι v + aux_sym_10153 r d * y :=
  (aux_lem_11522 (aux_sym_10311 r d) (x := ⟨_, add_mem (aux_sym_6811 r d v) (mul_mem (aux_sym_9707 r d) m)⟩) (h.map (r.ι.codRestrict _ (aux_sym_6811 r d)))
    ⟨⟨y, m⟩, Subtype.ext (add_sub_cancel_left _ _)⟩).imp fun _ => congrArg Subtype.val
theorem aux_lem_21399 (wt : auxDef_6781) (m : y ∈ r.A d) (h : ¬ (p : r.O) ∣ y) : ∃ i, ∃ w : (r.A (d + i))ˣ, y = r.τ.1 ^ i * w.1.1 := by
  obtain ⟨s, z, a, rfl⟩ := aux_sym_249 r m
  obtain ⟨i, v, s', u, rfl⟩ := aux_sym_500 (aux_sym_4892 wt) (s := s) fun q => h (dvd_add (by simpa only [map_natCast] using map_dvd r.ι q)
    ((Dvd.intro _ rfl : (p : r.O) ∣ aux_sym_10153 r d).mul_right z))
  obtain ⟨w, q⟩ := aux_decl_215 r u (add_mem (mul_mem (aux_sym_6289 r (d + i) d) (aux_sym_6811 r _ s')) (mono r le_self_add a))
  refine ⟨i, w, ?_⟩
  rw [q, map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.aux_sym_9569.2.2, ← up r d, ← aux_sym_7526 r d i]
  ring
def aux_decl_322 (B : ℕ → Subring r.O) (m : Monotone B) (t : ∀ d, r.A d ≤ B d) : Subring r.O where
  carrier := {y | ∃ d j, r.τ.1 ^ j * y ∈ B d}
  mul_mem' := fun ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem (m le_self_add a) (m le_add_self b)⟩
  one_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun {x y} ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [show r.τ.1 ^ (j + j') * (x + y) = r.τ.1 ^ j' * (r.τ.1 ^ j * x) + r.τ.1 ^ j * (r.τ.1 ^ j' * y) by ring]
    exact add_mem (mul_mem (t _ (aux_sym_6289 r _ _)) (m le_self_add a)) (mul_mem (t _ (aux_sym_6289 r _ _)) (m le_add_self b))⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨d, j, a⟩ => ⟨d, j, by rw [mul_neg]; exact neg_mem a⟩
def aux_sym_7019 : Subring r.O := aux_decl_322 r r.A (mono r) fun _ => le_rfl
theorem aux_mem_lem_852 (a : ℕ) (h : (p : r.O) ^ a * y ∈ aux_sym_7019 r) : y ∈ aux_sym_7019 r := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨d, j, h⟩ := h
    obtain ⟨s, z, m, q⟩ := aux_sym_249 r h
    obtain ⟨s', t⟩ := aux_decl_279 r (s := s) (z := r.τ.1 ^ j * (p ^ a * y) - r.τ⁻¹.1 ^ d * z) (by
      linear_combination (norm := (rw [aux_sym_10153]; ring1)) -q)
    refine ih ⟨d, d + j, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.1 t, mul_add, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact add_mem (mul_mem (aux_sym_6289 r d d) (aux_sym_6811 r d _)) m
theorem aux_eq_lem_15566 (wt : auxDef_6781) (m : y ∈ aux_sym_7019 r) (h : IsUnit y) : ∃ w ∈ aux_sym_7019 r, w * y = 1 := by
  obtain ⟨d, j, m⟩ := m
  obtain ⟨i, w, q⟩ := aux_lem_21399 r wt m (aux_sym_344 r ((r.τ.isUnit.pow j).mul h))
  obtain ⟨z, t⟩ := h.exists_left_inv
  have : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  exact ⟨z, ⟨d + i, i, (show r.τ.1 ^ i * z = r.τ.1 ^ j * w⁻¹.1.1 by
    linear_combination -(z * w⁻¹.1.1) * q + r.τ.1 ^ j * w⁻¹.1.1 * t - r.τ.1 ^ i * z * this) ▸ mul_mem (aux_sym_6289 r _ j) w⁻¹.1.2⟩, t⟩
theorem aux_lem_168 (k : ℕ) (y : r.O) : ∃ y₀ ∈ aux_sym_7019 r, ∃ w, y = y₀ + p ^ k * w := by
  induction k with
  | zero => exact ⟨0, zero_mem _, y, by simp⟩
  | succ k ih =>
    obtain ⟨y₀, m, w, rfl⟩ := ih
    obtain ⟨j, s, z, q⟩ := aux_sym_308 r w
    refine ⟨y₀ + p ^ k * (w - aux_sym_10153 r j * z), add_mem m (mul_mem (pow_mem (natCast_mem _ p) k) ⟨0, j, ?_⟩), r.τ⁻¹.1 ^ j * z, by
      rw [aux_sym_10153]; ring⟩
    exact (show r.τ.1 ^ j * (w - aux_sym_10153 r j * z) = r.ι s by linear_combination q - z * up r j) ▸ aux_sym_6811 r 0 s
theorem aux_sym_7160 {α β : r.O} (a : α ∈ aux_sym_7019 r) (b : β ∈ aux_sym_7019 r ⊔ Subring.closure {y}) (q : y = α + p * β) : y ∈ aux_sym_7019 r := by
  obtain ⟨d₀, j, a⟩ := a
  let B : ℕ → Subring r.O := fun d => r.A d ⊔ Subring.closure {r.τ.1 ^ j * y}
  have aux_sym_8287 : Monotone B := fun _ _ l => sup_le_sup_right (mono r l) _
  have aux_sym_2081 : ∀ d, r.A d ≤ B d := fun _ => le_sup_left
  have aux_sym_2552 : ∀ d, r.τ.1 ^ j * y ∈ B d := fun _ => le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
  obtain ⟨d₁, J, b⟩ := (sup_le (c := aux_decl_322 r B aux_sym_8287 aux_sym_2081) (fun _ ⟨d, i, h⟩ => ⟨d, i, aux_sym_2081 d h⟩)
    (Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, j, aux_sym_2552 0⟩))) b
  generalize hd : d₀ + d₁ + J = d
  let Z : Subring r.O := {
    carrier := {x | ∃ a ∈ r.A d, ∃ z ∈ B d, x = a + aux_sym_10153 r d * z}
    mul_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, mul_mem m m', _, add_mem (add_mem (mul_mem (aux_sym_2081 d m) n') (mul_mem n (aux_sym_2081 d m')))
        (mul_mem (aux_sym_2081 d (aux_sym_9707 r d)) (mul_mem n n')), by ring⟩
    one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, add_mem m m', _, add_mem n n', by ring⟩
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    neg_mem' := by
      rintro _ ⟨a, m, z, n, rfl⟩
      exact ⟨_, neg_mem m, _, neg_mem n, by ring⟩ }
  have le : B d ≤ Z := sup_le (fun x m => ⟨x, m, 0, zero_mem _, by simp⟩) (Subring.closure_le.2 (Set.singleton_subset_iff.2
    ⟨_, mono r (by omega) a, _, mul_mem (aux_sym_2081 d (aux_sym_6289 r d (d₀ + d₁ + j))) (aux_sym_8287 (by omega) b), by
      have := up r d
      rw [← hd] at this ⊢
      linear_combination r.τ.1 ^ j * q - r.τ.1 ^ j * β * this⟩))
  refine ⟨d, j, aux_sym_5831 r (B d) (fun x m => ?_) (aux_sym_2552 d)⟩
  obtain ⟨a, k, z, n, rfl⟩ := le m
  obtain ⟨s, a', m', rfl⟩ := aux_sym_249 r k
  exact ⟨s, _, add_mem (aux_sym_2081 d m') n, by ring⟩

end aux_sym_6671.aux_sym_4504.aux_sym_7689

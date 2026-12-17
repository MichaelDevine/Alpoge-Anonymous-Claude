import Proofs.Matrix.MatrixSubmoduleLinearMapLe9
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {g g' s s' : aux_sym_5046 n R} {w w' : auxDef_3015 l}

theorem of_ring_hom_lem_21 {R' : Type} [CommRing R'] (φ : R →+* R') (g : aux_sym_5046 n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, aux_sym_7816, aux_sym_7816]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem of_ring_hom_lem_175 {R' : Type} [CommRing R'] (φ : R →+* R') (h : aux_sym_10576 H.L g) : aux_sym_10576 H.L (φ.mapMatrix g) :=
  aux_lem_1673 fun i => sub_eq_zero.1 (by rw [← of_ring_hom_lem_21, h, sub_self, map_zero])
theorem of_ring_hom_lem_12 {R' : Type} [CommRing R'] (φ : R →+* R') (h : aux_sym_87 H w g) : aux_sym_87 H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure aux_sym_9970 (w : auxDef_3015 l) (g g' : aux_sym_5046 n R) : Prop where
  inv : g * g' = 1
  hm : aux_sym_10576 H.L g
  mon : aux_sym_87 H w g
  aux_sym_2804 : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem aux_sym_9970.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : aux_sym_9970 H w g g') : aux_sym_9970 H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], of_ring_hom_lem_175 φ h.hm, of_ring_hom_lem_12 φ h.mon, fun a b k p q => by simp [h.aux_sym_2804 a b k p q]⟩
theorem aux_sym_9970.aux_sym_254 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, aux_sym_9970 H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : aux_sym_9970 H w g g' :=
  have k : ∀ {M N : aux_sym_5046 n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], aux_lem_1673 fun j => k fun i => by rw [of_ring_hom_lem_21, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).aux_sym_2804 a b k p q)⟩
theorem aux_sym_9970.aux_lem_361 (δ : AuxNs1249 H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : aux_sym_9970 H w g g') (h' : aux_sym_9970 H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := aux_sym_10.aux_sym_5469.1 (δ.tor (A := ⊤) ((h.hm.aux_decl_130 h.inv).mul h'.hm) (aux_sym_10.aux_eq_lem_16063 (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.aux_sym_76 (h.mon.aux_decl_130 h.inv)) fun _ => trivial)
  replace e : s = g * aux_sym_10.aux_sym_2003 H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.aux_sym_8325.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.aux_sym_2804 a b k hb ha
    rwa [e, aux_sym_10.aux_sym_2003, mul_diagonal, h.aux_sym_2804 a b k hb ha, one_mul, hb, aux_sym_10.aux_eq_lem_6988] at this)
  rw [aux_sym_10.aux_eq_lem_4341, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def auxDef_12314 (w : auxDef_3015 l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.aux_lem_33495 (σ : Std H) : {w | auxDef_12314 H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : auxDef_3015 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.aux_eq_lem_16246 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.aux_sym_5505 (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, AuxNs11 H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : auxDef_12314 H w := by
  have r := aux_sym_10.aux_sym_6287 (Λ := ⊤) σ
  have p : ∀ k, AuxNs11 H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : auxDef_3015 l}, (∀ v, AuxNs11 H 1 ⊤ v → AuxNs11 H 1 ⊤ (w v)) → ∀ v, AuxNs11 H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, AuxNs11 H 1 ⊤ v → AuxNs11 H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.aux_sym_9805 r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.aux_sym_82)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, AuxNs11 H 1 ⊤ v → AuxNs11 H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.aux_sym_9805 r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.aux_sym_82)).resolve_right fun c => a.aux_decl_246 (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem aux_eq_lem_7985 [Nontrivial R] (h : aux_sym_87 H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (aux_sym_10.aux_ne_zero_lem_562 e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem aux_sym_8465.aux_decl_795 {k : Type} [Field k] {g g' : aux_sym_5046 n k} (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k) (μ : aux_sym_1905 H k) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) :
    ∃ w, auxDef_12314 H w ∧ ∃ s s', aux_sym_9970 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.aux_mem_lem_2332 (Λ := ⊤) μ (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) hm e (fun _ _ _ a => (a trivial).elim)
    (aux_iff_lem_2092.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := γ.aux_sym_8325.aux_lem_12184 ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.subring_eq_lem_2 aux_sym_9003
  obtain ⟨u', aux_sym_8753, aux_sym_10939, -⟩ := γ.aux_lem_3476 (aux_lem_27901 u1)
  obtain ⟨r, -, r2, -⟩ := γ.aux_lem_3476 (mul_mem (aux_lem_27901 v1) s1)
  have h1 := h.mul s2
  have e1 := aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_16063 aux_sym_10939 e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.aux_sym_8325.base.1
  choose a ha using fun j => aux_sym_10.aux_ne_zero_lem_562 e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (aux_lem_27901 v1) s1) (aux_lem_7219 (aux_sym_10.aux_sym_10577 z))
  obtain ⟨t, t2, aux_sym_9222, -⟩ := γ.aux_lem_3476 t1
  have h2 : aux_sym_87 H (w'.trans w) _ := h1.mul (aux_sym_10.aux_lem_4425 (aux_sym_10.aux_sym_10577 z))
  have e2 := aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_16063 aux_sym_10939 e) aux_sym_9222
  have aux_sym_1112 := ((γ.aux_le_lem_5300 (aux_lem_27901 u1)).1.mul hm).mul (γ.aux_le_lem_5300 t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 aux_sym_1112
  have aux_sym_9368 := aux_eq_lem_7985 (h2.aux_decl_130 e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.aux_sym_8325.aux_sym_5505 (aux_eq_lem_7985 h1 e1) aux_sym_9368 fun y p => (aux_sym_6212 y p).trans_eq ?_, _, _, ⟨e2, aux_sym_1112, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have aux_sym_3336 : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) aux_sym_3336
    obtain rfl : a c = i := by_contra fun f => ha c (h1.aux_sym_139 aux_sym_3336 q _ f)
    rw [aux_sym_10.aux_sym_2003, mul_diagonal, p, aux_sym_10.aux_eq_lem_6988, hz]
  · have := mul_mem (aux_mem_lem_2386 δ (aux_sym_1112.aux_decl_130 e2) (mul_eq_one_comm.1 e2) (h2.aux_decl_130 e2) aux_sym_9368 (fun _ _ => AddSubgroup.mem_top _) aux_sym_8753) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), aux_sym_9222, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 aux_sym_10939,
      one_mul] at this

open TensorProduct in
theorem Std.aux_lem_30536 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : aux_sym_5046 n K} (s : aux_sym_9970 H w t t') :
    ∃ g g' : aux_sym_5046 n ℚ, aux_sym_9970 H w g g' := by
  obtain ⟨c, hc⟩ := aux_sym_10.aux_lem_11270 σ
  obtain ⟨e1, e2⟩ := aux_sym_9970.aux_lem_361 ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, aux_sym_9970.aux_sym_254 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.aux_sym_8619 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : aux_sym_5046 n k, aux_sym_9970 H w g g') : ∃ g g' : aux_sym_5046 n ℚ, aux_sym_9970 H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (aux_sym_9398 (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.aux_lem_30536 hw ((aux_sym_9970.aux_sym_254 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def aux_sym_43 (r : R) (δ : aux_sym_5046 n ℤ) : aux_sym_5046 n R := r • δ.map (Int.cast : ℤ → R)
theorem eq_of_ring_hom_lem_215 {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : aux_sym_5046 n ℤ) : φ.mapMatrix (aux_sym_43 r δ) = aux_sym_43 (φ r) δ := by
  ext; simp [aux_sym_43]
theorem aux_sym_9970.aux_sym_10485 {N : ℤ} {δ δ' : aux_sym_5046 n ℤ} (aux_sym_3759 : N ≠ 0) (h : aux_sym_9970 H w (aux_sym_43 (N : ℚ)⁻¹ δ) (aux_sym_43 (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    aux_sym_9970 H w (aux_sym_43 r δ) (aux_sym_43 r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 aux_sym_3759 : (N : ℚ) ≠ 0))
  rw [← eq_of_ring_hom_lem_215, ← eq_of_ring_hom_lem_215]
  refine (aux_sym_9970.aux_sym_254 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [eq_of_ring_hom_lem_215, eq_of_ring_hom_lem_215, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.aux_sym_6069 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : aux_sym_5046 n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : aux_sym_5046 n k, aux_sym_9970 H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → aux_sym_9970 H w (aux_sym_43 r δ) (aux_sym_43 r δ') := by
  by_cases h : ∃ g g' : aux_sym_5046 n ℚ, aux_sym_9970 H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : aux_sym_5046 n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, aux_sym_43 ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.aux_sym_10485 (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.aux_sym_8619 hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem aux_lem_11768 : auxDef_11238 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.aux_sym_9587
  obtain ⟨c2, h2⟩ := aux_lem_14711 (H := H)
  have := σ.aux_lem_33495.to_subtype
  choose aux_sym_10146 D D' hD using fun w : {w | auxDef_12314 H w} => σ.aux_sym_6069 w.2.1
  obtain ⟨aux_sym_10046, h4⟩ := Finite.exists_le aux_sym_10146
  obtain ⟨c, e1, e2, aux_sym_7858⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, aux_sym_10146 w ≤ c := ⟨c1 + c2 + aux_sym_10046, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | auxDef_12314 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : aux_sym_5046 n k, aux_sym_9970 H w.1 g g'}).image fun w => D w c (aux_sym_7858 w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (aux_sym_7858 w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [aux_sym_43, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : aux_sym_5046 n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = aux_sym_43 r d * k := fun d k => by
    rw [aux_sym_43, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, aux_sym_8422 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (aux_sym_7858 w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.aux_lem_22736 b).1, s.hm.mul (γ.aux_lem_22736 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, aux_sym_3055, s, s', s1, s2⟩ := (γ.map φ).aux_decl_795 (δ.map φ) (h2 c e2 _ u) (of_ring_hom_lem_175 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, aux_sym_3055⟩ c (aux_sym_7858 _) ⟨_, _, u, _, _, s1⟩ R r hr
  have aux_sym_5336 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.aux_decl_130 t.inv).mul h.2) (aux_sym_10.aux_eq_lem_16063 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (aux_sym_9970.aux_lem_361 (δ.map φ) aux_sym_3055.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, aux_sym_3055⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, aux_sym_5336, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', aux_sym_8407, aux_sym_6691, -⟩ := γ.aux_lem_3476 b
  have aux_sym_5555 := mul_mem aux_sym_5336 aux_sym_8407
  rw [mul_assoc, mul_assoc, aux_sym_6691, mul_one] at aux_sym_5555
  have aux_sym_3657 := (γ.map φ).aux_mem_lem_1045 (δ.map φ) (aux_sym_6413 φ γ.two aux_sym_5555) (of_ring_hom_lem_12 φ ((t.mon.aux_decl_130 t.inv).mul (hD _ c (aux_sym_7858 _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.aux_eq_lem_7919 (aux_sym_10.aux_sym_6287 σ) aux_sym_3657 fun z p =>
    ⟨(σ.aux_mem_lem_99 aux_sym_3657).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (aux_sym_3055.2.2 _)))⟩) y)
  rfl

end aux_sym_6671.aux_sym_5566

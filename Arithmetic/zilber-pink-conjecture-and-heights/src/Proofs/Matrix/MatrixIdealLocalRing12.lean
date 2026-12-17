import Proofs.Matrix.MatrixLinearMapRingHomDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464 aux_sym_918)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : aux_sym_5046 n R} {v : Rˣ}
def aux_sym_8909 (A : Subring R) : Subring (aux_sym_5046 n R) := (A.subtype.mapMatrix : aux_sym_5046 n A →+* aux_sym_5046 n R).range
theorem aux_iff_lem_981 : M ∈ aux_sym_8909 A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem aux_lem_706 {a : R} (h : a ∈ A) (k : M ∈ aux_sym_8909 A) : a • M ∈ aux_sym_8909 A := aux_iff_lem_981.2 fun i j => mul_mem h (aux_iff_lem_981.1 k i j)
theorem aux_mem_lem_800 (γ : aux_sym_2617 H A) (h : M ∈ G H Λ A) : M ∈ aux_sym_8909 A := aux_iff_lem_981.2 (aux_sym_10.aux_mem_lem_2079 γ.d.two h)
variable (A v) in
def aux_sym_8690 (M N : aux_sym_5046 n R) : Prop := v⁻¹.1 • (M - N) ∈ aux_sym_8909 A
theorem aux_sym_8690.rfl : aux_sym_8690 A v M M := by rw [aux_sym_8690, sub_self, smul_zero]; exact zero_mem _
theorem aux_sym_8690.mul (h : aux_sym_8690 A v M N) (h' : aux_sym_8690 A v M' N') (a : M' ∈ aux_sym_8909 A) (b : N ∈ aux_sym_8909 A) : aux_sym_8690 A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [aux_sym_8690, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem aux_sym_8690.aux_decl_375 (h : aux_sym_8690 A v M N) (a : v.1 ∈ A) (b : N ∈ aux_sym_8909 A) : M ∈ aux_sym_8909 A := by
  simpa [smul_smul] using add_mem (aux_lem_706 a h) b
theorem aux_sym_8690.aux_sym_4629 (h : aux_sym_8690 A v M N) {k k' : aux_sym_5046 n R} (a : k ∈ aux_sym_8909 A) (b : k' ∈ aux_sym_8909 A) : aux_sym_8690 A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [aux_sym_8690, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem aux_iff_lem_1376 {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem aux_eq_lem_8010 (γ : aux_sym_2617 H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ aux_sym_3053 H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.toAuxStruct77
  have hj := aux_ne_zero_lem_1050 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.aux_sym_3150 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := aux_sym_8482 γ.d.toAuxStruct77 hm
  obtain ⟨r, r1, r2⟩ := aux_eq_lem_11576 up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨aux_mem_lem_2514 c (aux_mem_lem_1490 e h) (-(r * a⁻¹.1)) a.1, _, aux_lem_12128 δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, aux_sym_5287 c (aux_mem_lem_1490 e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_8999 δ hj _), mul_one, ← mul_assoc, aux_eq_lem_8999 δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : aux_sym_5046 n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem aux_iff_lem_235 : aux_sym_918 O v g ↔ aux_sym_8690 O.toSubring v g 1 := by
  simp only [aux_sym_918, aux_sym_8690, aux_iff_lem_981, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem aux_lem_21176 (d : idealDef O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem aux_decl_686 (d : idealDef O v) {M : aux_sym_5046 n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ aux_sym_8690 O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [aux_sym_8690, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, aux_iff_lem_981, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (aux_lem_21176 d _)
theorem aux_eq_lem_11113 (γ : aux_sym_2617 H O.toSubring) (d : idealDef O v) (h : g ∈ G H Λ ⊤) (c : aux_sym_8690 O.toSubring v g 1) :
    ∃ a ∈ aux_sym_10408 H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ aux_sym_10408 H Λ ⊤ 1, g = a * t * a' ∧ aux_sym_8690 O.toSubring v a 1 ∧
      aux_sym_8690 O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := aux_sym_10.aux_lem_1765 γ.d.two (γ.d.int h (aux_iff_lem_981.1 (c.aux_decl_375 (aux_sym_1959 d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := aux_lem_3476 γ.d.toAuxStruct77 m
  rw [← aux_decl_686 d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.aux_decl_164 γ.d (residue _) (fun a b => aux_sym_6287 (Λ := ⊤) γ.d.aux_sym_8325 a b trivial)
    (aux_lem_5962 γ.d.toAuxStruct77 m) e (aux_mem_lem_1235 m) (aux_mem_lem_1235 m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := aux_lem_361 (γ.map (residue _)).d (one_mem _) aux_lem_25729 (by rw [one_mul, mul_one, aux_eq_lem_9392]) (one_mem _)
    (mem_of_ring_hom_lem_22 _ γ.d.two a1) (mem_of_subring_lem_20 _ (fun _ _ => trivial) t1) (mem_of_ring_hom_lem_22 _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, mem_of_ring_hom_lem_22 _ γ.d.two a1, _, mem_of_subring_lem_20 _ (fun a _ => a.2) t1, _, mem_of_ring_hom_lem_22 _ γ.d.two a2, rfl, (aux_decl_686 d).1 f.symm, (aux_decl_686 d).1 f'.symm⟩
end
variable (E : aux_sym_2464 p ε K F) {a : K} {r : ℤ} {g g' : aux_sym_5046 n K}
def aux_sym_2693 : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem aux_sym_390 : (0 : ℤ) < ε := Int.natCast_pos.2 E.aux_sym_7164.2.2.2.2.2
theorem aux_lem_102 : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.aux_sym_7164.2.2.2.1, ← map_natCast E.ι, ← E.aux_sym_7164.2.2.1]; rfl)
theorem aux_eq_lem_502 (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← aux_lem_102, ← map_zpow]; rfl
theorem aux_eq_lem_5896 (q) : (H.aux_sym_9569 q E.ϖ).map E.ι = H.aux_sym_9569 ((ε : ℤ) • q) E.v := (aux_sym_10593 E.ι q _).trans (by rw [aux_lem_102, aux_eq_lem_11501])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (aux_sym_1959 E.aux_sym_7164.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (aux_iff_lem_1376 b).trans ((aux_sym_1959 E.aux_sym_7164.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, aux_eq_lem_502, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((aux_sym_1959 E.aux_sym_7164.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem aux_sym_5155 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, aux_sym_390 E])
theorem aux_lem_28161 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem aux_iff_lem_811 : g.map E.ι ∈ aux_sym_8909 E.O.toSubring ↔ g ∈ aux_sym_8909 E.W.toSubring := by
  rw [aux_iff_lem_981, aux_iff_lem_981]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def aux_sym_8248 : aux_sym_5046 n K →* aux_sym_5046 n F where
  toFun g := H.aux_sym_9569 (-ν) E.v * g.map E.ι * H.aux_sym_9569 ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, aux_eq_lem_9752]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.aux_sym_9569 ν E.v), aux_eq_lem_1721, one_mul]
theorem aux_eq_lem_5002 : aux_sym_8248 H ν E g = H.aux_sym_9569 (-ν) E.v * g.map E.ι * H.aux_sym_9569 ν E.v := rfl
theorem aux_eq_lem_9963 (i j) : aux_sym_8248 H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := aux_eq_lem_735 _ _ _ i j
variable (γ : aux_sym_2617 H E.W.toSubring)
include γ
theorem aux_sym_8570 : aux_sym_2617 H K := γ.map E.W.toSubring.subtype
theorem aux_sym_5207 : aux_sym_2617 H E.O.toSubring := γ.map (aux_sym_2693 E)
theorem aux_sym_10862 : aux_sym_2617 H F := (aux_sym_8570 E γ).map E.ι
theorem aux_mem_lem_2001 (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := mem_of_ring_hom_subring_lem _ (aux_sym_8570 E γ).d.two (fun _ _ => trivial) h
theorem aux_mem_lem_2546 (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := mem_of_ring_hom_subring_lem _ (aux_sym_8570 E γ).d.two (fun a => (E.int a).2) h
theorem aux_mem_lem_2353 (h : g ∈ G H Λ ⊤) : aux_sym_8248 H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _)) (aux_mem_lem_2001 E γ h)) (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _))
theorem aux_mem_lem_2466 {Ψ} (h : g ∈ U H ⊤ Ψ) : aux_sym_8248 H ν E g ∈ U H ⊤ Ψ := aux_mem_lem_1243 (mem_of_ring_hom_lem_22 _ (aux_sym_8570 E γ).d.two h)
theorem aux_eq_lem_5001 (i) : aux_sym_8248 H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [aux_eq_lem_5002, show (x H i a).map E.ι = _ from aux_sym_1708 E.ι (aux_sym_8570 E γ).d.two i a, aux_eq_lem_6558, mul_assoc, aux_eq_lem_9752, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem aux_decl_306 (h : g ∈ G H Λ ⊤) (c : aux_sym_8690 E.O.toSubring E.v (aux_sym_8248 H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : aux_sym_7723 H Λ 1 := aux_sym_6287 γ.d.aux_sym_8325
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := aux_eq_lem_11113 (aux_sym_5207 E γ) E.aux_sym_7164.2.1 (aux_mem_lem_2353 E γ h) c
  refine γ.d.int h (aux_iff_lem_981 (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (aux_sym_8570 E γ).d.aux_sym_10505 r.aux_sym_191 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := aux_lem_361 (aux_sym_10862 E γ).d (aux_mem_lem_2466 E γ b) (aux_lem_5962 (aux_sym_10862 E γ).d.toAuxStruct77 (aux_mem_lem_2353 E γ s1)) (by
    have := aux_sym_87.aux_sym_1814 (w := w) (g := aux_sym_8248 H ν E s) (fun i j f => by rw [aux_eq_lem_9963, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (aux_mem_lem_2466 E γ b') a1 (aux_mem_lem_1216 t1) a2 e
  have k : ∀ {ρ u}, u ∈ aux_sym_10408 H Λ ⊤ ρ → aux_sym_8690 E.O.toSubring E.v (aux_sym_8248 H ν E u) 1 → u ∈ aux_sym_8909 E.W.toSubring := fun b c =>
    aux_iff_lem_981.2 (γ.d.aux_mem_lem_2115 b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (aux_eq_lem_5813 (aux_sym_8570 E γ).d.toAuxStruct77 b i).symm ▸ one_mem _
      have := aux_iff_lem_981.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, aux_eq_lem_9963, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact aux_sym_5155 E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((aux_iff_lem_811 E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← aux_eq_lem_1721 ν E.v, ← mul_assoc, aux_eq_lem_8977 (aux_mem_lem_1216 t1) (subring_mem_lem_12 _ _), ← f, aux_eq_lem_5002]
    simp only [mul_assoc, aux_eq_lem_1721, mul_one]
    rw [← mul_assoc, aux_eq_lem_1721, one_mul]]
  exact aux_mem_lem_800 (aux_sym_5207 E γ) (aux_sym_10.aux_lem_7219 (Λ := Λ) t1)
theorem aux_sym_187 (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : AuxStruct224 H Λ E.W.toSubring E.ϖ g 0)
    (c : aux_sym_8248 H ν E g ∈ aux_sym_8909 E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, aux_sym_8690 E.O.toSubring E.v (aux_sym_8248 H ν E g) (k.map E.ι) := by
  have σ := γ.d.aux_sym_8325
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have φ := aux_sym_1959 E.aux_sym_7164.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ aux_sym_8909 E.O.toSubring := fun a => (aux_iff_lem_811 E).2 (aux_mem_lem_800 γ a)
  let J : Submonoid (aux_sym_5046 n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, aux_sym_8690 E.O.toSubring E.v (aux_sym_8248 H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.aux_decl_375 φ.mem (ci a')) (ci a)⟩ }
  have h_step_53784 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 aux_sym_7635 b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← aux_eq_lem_502, ← map_mul] at b
      refine ⟨_, aux_sym_10.aux_mem_lem_2281 i0 ((L _).2 ⟨aux_sym_7635, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [aux_eq_lem_5001 E γ, e, ← aux_eq_lem_502, ← map_mul, ← aux_sym_1708 E.ι h_step_28931.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [aux_eq_lem_5001 E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine aux_sym_1708 E.O.toSubring.subtype (aux_sym_5207 E γ).d.two i ⟨_, b⟩ ▸ (aux_decl_686 E.aux_sym_7164.2.1).1 ?_
    rw [aux_sym_1708 _ (aux_sym_5207 E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((aux_lem_21176 E.aux_sym_7164.2.1 _).2 (by
      have := aux_lem_28161 E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), aux_eq_lem_213]
  obtain ⟨u, u1, _, ⟨s, s0, j, aux_sym_7167, aux_sym_4350, rfl⟩, rfl⟩ := AuxNs334 h_step_28931 σ (Z := {z | ∃ s ∈ aux_sym_3053 H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi aux_sym_5336 e a _ ⟨s, ⟨s1, w, s2⟩, y, aux_sym_2778, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, aux_sym_838⟩ := s2.1.pass h_step_28931 s1 hi aux_sym_5336
    obtain ⟨j', -, e2, aux_sym_1323, aux_sym_1492, -⟩ := s2.1.pass h_step_28931 s1 (aux_ne_zero_lem_1050 e hi) (aux_mem_lem_1490 e aux_sym_5336)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, aux_sym_838]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (h_step_53784 _ _ p1 p2 f) aux_sym_2778, mul_mem (aux_sym_10.aux_mem_lem_1901 p1 p2 trivial) y2, rfl⟩, by
        rw [aux_eq_lem_213, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := aux_eq_lem_8010 γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, aux_sym_3053.mul ⟨s1, w, s2⟩ r1, _, mul_mem (h_step_53784 j' (c * a⁻¹.1) aux_sym_1323 aux_sym_1492 ?_) aux_sym_2778,
      mul_mem (aux_sym_10.aux_mem_lem_1901 aux_sym_1323 aux_sym_1492 trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, aux_eq_lem_16109 e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (aux_lem_5962 h_step_28931 s1) aux_sym_1323 (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (aux_sym_6287 σ) ⟨1, aux_sym_3053.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, aux_sym_3053.mul (aux_sym_3053.tor (aux_sym_10577 t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.aux_sym_208
  obtain ⟨q, s, s1, w, s2, rfl⟩ := aux_eq_lem_2243 (aux_sym_1959 E.aux_sym_7164.1) γ s0
  obtain ⟨μ, hμ⟩ := aux_decl_343 w ν
  have hq := aux_mem_lem_2359 (aux_sym_1959 E.aux_sym_7164.1) γ ((AuxStruct224.aux_sym_10408 u1).aux_lem_2609 (((AuxStruct224.aux_sym_9569 q).aux_lem_12219 (.G s1)).aux_lem_12219 (.U aux_sym_4350))) h
  have e1 : aux_sym_8248 H ν E (H.aux_sym_9569 q E.ϖ * s) = H.aux_sym_9569 (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [aux_eq_lem_5002, Matrix.map_mul, aux_eq_lem_5896, ← mul_assoc, aux_lem_19528, mul_assoc, aux_sym_87.aux_sym_9569 (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, aux_lem_19528]
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_lem_3476 h_step_31654 (mul_mem (aux_mem_lem_2546 E γ s1) ((aux_sym_5207 E γ).d.int (aux_mem_lem_2353 (ν := ν) E γ (aux_le_lem_6528 aux_sym_4350))
    (aux_iff_lem_981.1 (aux_sym_7167.elim fun _ a => a.2.aux_decl_375 φ.mem (ci a.1)))))
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_sym_5207 E γ).d.aux_mem_lem_2482 (aux_mem_lem_2466 (ν := ν) E γ u1) (subring_mem_lem_12 (-ν + (ε : ℤ) • q + μ) E.v) (aux_iff_lem_981.1 (by
    have := mul_mem c (aux_mem_lem_800 (aux_sym_5207 E γ) aux_sym_2778)
    rwa [map_mul, map_mul, e1, mul_assoc (H.aux_sym_9569 _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := aux_lem_15979 φ σ fun i => by
    have := aux_sym_10.aux_mem_lem_2079 (aux_sym_5207 E γ).d.two (aux_sym_10.aux_lem_7219 (Λ := Λ) aux_sym_6691) i i
    rwa [AuxNs4060.aux_sym_9569, diagonal_apply_eq] at this
  obtain ⟨s', aux_sym_7098, aux_sym_9858⟩ := aux_lem_3476 h_step_28931 s1
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := aux_eq_lem_13360 (Λ' := Λ') σ (aux_sym_390 E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.aux_decl_130 aux_sym_9858).ex h_step_28931 aux_sym_7098 i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, aux_sym_5336, w', aux_sym_5555, aux_sym_3657⟩ := aux_eq_lem_12810 γ.x aux_sym_9003
  obtain ⟨k', aux_sym_9236, aux_sym_4183⟩ := aux_lem_3476 h_step_28931 aux_sym_5336
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, aux_sym_5286, one_mul]; exact .rfl⟩ aux_sym_7167) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := h_step_28931.aux_sym_110 (aux_mem_lem_19 Λ) nd hs ((aux_sym_4018 h_step_28931).1 u1)
    refine aux_mem_lem_742 fun i c => h_step_53784 i _ (aux_ne_zero_lem_181 ((hs i).1 c)) ((hs i).1 c).1 (aux_mem_lem_1529 h_step_31654 (aux_sym_5207 E γ).d.toAuxStruct77 nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := aux_sym_10.aux_mem_lem_2079 (aux_sym_5207 E γ).d.two (aux_sym_10.aux_lem_27901 aux_sym_8407)
    simpa only [aux_sym_5566.F, map_list_prod, List.map_map, Function.comp_def, aux_eq_lem_5001 E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 aux_sym_4183, mul_assoc]
    exact mul_mem aux_sym_9236 (aux_mem_lem_1132 (aux_sym_3547 γ.x γ.d (ν := ν) (mul_mem (aux_mem_lem_1132 aux_sym_5336 fun i a => ((L _).1 a).1) s1) fun a b f =>
      aux_sym_5555.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, aux_sym_3657, aux_sym_6212, hμ])) fun i a =>
        (L _).2 ⟨a.1, (aux_iff_lem_1787.1 a).2 ▸ dvd_zero _⟩)
end aux_sym_6671.aux_sym_5566.AuxNs3190

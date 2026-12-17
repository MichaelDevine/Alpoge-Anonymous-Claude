import Proofs.Polynomial.PolyPowerSeriesMatrixEq8
import Proofs.Matrix.MatrixLinearMapLocalRing2
import Proofs.Matrix.MatrixDetSubgroup9
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : AuxStruct24 l}

theorem AuxNs1361.aux_sym_5927 (c : AuxNs1361 H i j m ν) (c' : AuxNs1361 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.aux_sym_7140 ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.aux_sym_7140, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.aux_sym_233.ne'
theorem Std.aux_sym_187 (σ : Std H) (c : AuxNs1361 H i j m ν) (c' : AuxNs1361 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.aux_decl_166 c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.aux_sym_231
  obtain ⟨_, _, η, d⟩ := σ.aux_lem_22895 z
  have := d.two
  rw [e, sub_dotProduct, c.aux_sym_5927 d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.aux_sym_5927 d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.aux_sym_168 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := aux_sym_10.aux_sym_6287 (Λ := ⊤) σ
  have nn : ∀ {a}, AuxNs11 H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.aux_lem_23682 r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.aux_lem_22895 s.1.aux_sym_82
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.aux_mem_lem_1982 (σ.aux_decl_166 d (σ.base.1 t) (by simpa using h2)).1, trivial, aux_sym_10.aux_lt_lem_574 (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (aux_lem_10987 (aux_sym_8801 (H.wt i) ν) η).imp fun _ e => by rw [← e, c.aux_sym_74, h]
  exact (σ.aux_sym_9805 r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem aux_eq_lem_3462 (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, aux_eq_zero_lem_763, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem mem_of_submonoid_lem {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def aux_sym_180 (r : R) (h : aux_sym_3583 n R) (M : aux_sym_5046 2 R) : aux_sym_3583 n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def aux_sym_3505 (r : R) (h : aux_sym_3583 n R) : Submonoid (GL (Fin 2) R × aux_sym_5046 n R) where
  carrier := {a | ∀ M, a.2 *ᵥ aux_sym_180 i j r h M = aux_sym_180 i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : aux_sym_5046 n F} (γ : aux_sym_8465 H F) (δ : AuxNs1249 H F) (c : AuxNs1361 H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem aux_sym_8465.aux_sym_1319 (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have aux_sym_6886 : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (aux_sym_10.aux_sym_3209 q.ne')).1 p).resolve_right fun f => by rw [f, c.aux_sym_4350] at q; omega
  have r : aux_sym_7723 H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.aux_sym_4350]; omega
  have up : ∀ {u : aux_sym_5046 n F}, u ∈ aux_sym_10408 H Λ ⊤ ν → ∃ a, u = x H i a := aux_sym_10.aux_lem_13099 (P := fun u => ∃ a, u = x H i a) ⟨0, (aux_eq_lem_213 i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [aux_sym_6886 p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.aux_sym_9418 c.aux_sym_231 a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, aux_sym_7098⟩, v, v1, f⟩ := γ.aux_eq_lem_9023 r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, aux_sym_9858, -⟩ := γ.aux_lem_3476 s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (aux_sym_10.aux_sym_139 e)
  simp only [mulVec_smul, aux_eq_lem_3462] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.aux_sym_9418 c.aux_sym_231, neg_add_cancel, aux_eq_lem_213, one_mul], ← mulVec_mulVec, aux_eq_lem_3462] at h1
  obtain ⟨z, hz⟩ := aux_sym_10.aux_ne_zero_lem_562 aux_sym_9858 i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have aux_sym_3055 := γ.aux_sym_8325.aux_eq_lem_7919 r aux_sym_7098 fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := aux_sym_6886 p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = aux_sym_261 w _) ▸ p
  obtain ⟨y, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 (δ.tor (A := ⊤) (γ.aux_le_lem_5300 s1).1 aux_sym_9858
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun aux_sym_3055 _)))) fun _ => trivial)
  exact ⟨_, aux_sym_10.aux_sym_10577 y, _, by rw [f, aux_sym_10.aux_eq_lem_10068, mul_assoc, γ.aux_sym_9418 c.aux_sym_231]⟩
theorem aux_sym_8465.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : aux_sym_3583 n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.aux_sym_1319 δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 t
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := aux_sym_3569 (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (aux_mem_lem_681 (S := aux_sym_10112 ν) (i := i) (by simp [aux_sym_10112, c.two])
    (by simp [aux_sym_10112, c.two]) (χ a)) (fun p q => by_contra fun f => q (aux_sym_6691 p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, aux_sym_1708 _ γ.two, ← mulVec_mulVec, aux_sym_10.aux_sym_2003, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ aux_sym_8407 h'⟩
omit δ hΛ in
theorem aux_sym_8465.aux_sym_1168 : ∃ (r : F) (h : aux_sym_3583 n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ aux_sym_3505 i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ aux_sym_3505 i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = aux_sym_10.aux_sym_78 u (H.wt i) * A.1 1 1 → (A, aux_sym_10.aux_sym_2003 H u) ∈ aux_sym_3505 i j r h := by
  obtain ⟨p, hp, up⟩ := γ.aux_sym_106 (γ.aux_sym_3150 c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : aux_sym_3583 n F)) := fun s => by
    rw [aux_eq_lem_10312, aux_sym_10.aux_sym_5505 c γ.two hp, aux_sym_10.aux_eq_lem_11262]
  have aux_sym_1323 := q i
  have aux_sym_1492 := q j
  have aux_sym_4257 := aux_eq_lem_10312 (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have aux_sym_9620 : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ submoduleDef_96 H F {0} := aux_sym_3569 (aux_mem_lem_2560 (S := {H.wt i}) rfl) (aux_mem_lem_393 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.aux_sym_2786)
  rw [c.two] at aux_sym_1323
  rw [c.aux_sym_4350] at aux_sym_1492
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, aux_sym_9620 i c.aux_sym_231, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [aux_sym_180, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, aux_eq_zero_lem_763, aux_sym_1323, aux_sym_1492, aux_sym_4257,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have aux_sym_6438 : aux_sym_10.aux_sym_78 u (H.wt j) = (aux_sym_10.aux_sym_78 u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← aux_sym_10.aux_eq_lem_11489, c.aux_sym_2786, aux_sym_10.aux_eq_lem_6508])
  have aux_sym_6135 := (aux_sym_10.aux_sym_78 u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have aux_sym_1912 := right_ne_zero_of_mul a3
  simp only [aux_sym_180, mulVec_add, mulVec_smul, show aux_sym_10.aux_sym_2003 H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [aux_sym_10.aux_sym_2003, mulVec_diagonal, f, aux_sym_10.aux_eq_lem_6508, aux_sym_9620 a, -mulVec_single, -mulVec_mulVec]]
  simp only [aux_sym_10.aux_sym_2003, aux_sym_10.aux_eq_lem_11262, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, aux_sym_6438, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : aux_sym_3583 n F} {A : GL (Fin 2) F}
theorem aux_sym_7974 (b : (A, g) ∈ aux_sym_3505 i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [aux_sym_180, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem aux_sym_9867 (aux_sym_6612 : r ≠ 0) (b : (A, g) ∈ aux_sym_3505 i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [aux_sym_180, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, aux_sym_6612, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem aux_sym_115 (aux_sym_9412 : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ aux_sym_3505 i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [aux_sym_180, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, aux_sym_9412, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem aux_sym_7706 {M : aux_sym_5046 2 F} {s : F} (e : (M - s • (1 : aux_sym_5046 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def detTraceSubgroupDef_2 : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : aux_sym_5046 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem aux_sym_10299 [Finite F] (aux_sym_8265 : detTraceSubgroupDef_2 F) {S : Submonoid (aux_sym_5046 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : aux_sym_3583 n k} {z : k}
    (v0 : v ≠ 0) (aux_sym_6589 : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, aux_sym_6612, h0, a1, a2, a3⟩ := γ.aux_sym_1168 c
  obtain ⟨η, hη⟩ := γ.aux_sym_8325.aux_sym_168 c.aux_sym_231
  have aux_sym_9412 : i ≠ j := fun e => by have := c.aux_sym_4350; rw [← e, c.two] at this; omega
  have h_step_27377 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have aux_sym_2765 : ∀ {A B g g'}, (A, g) ∈ aux_sym_3505 i j r h → (B, g') ∈ aux_sym_3505 i j r h → (A * B, g * g') ∈ aux_sym_3505 i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := aux_sym_10.aux_lem_28196 (P := fun g => ∃ A, (A, g) ∈ aux_sym_3505 i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(aux_sym_10.aux_sym_78 u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s aux_sym_6612]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, aux_sym_2765 p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ aux_sym_3505 i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ aux_sym_3505 i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, aux_sym_2765 b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => mem_of_submonoid_lem b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have aux_sym_6438 := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at aux_sym_6438
    exact (hS B).2 ⟨_, h2 (aux_sym_10.aux_sym_10577 _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul aux_sym_6438) (right_ne_zero_of_mul aux_sym_6438)) ^ η s) B d
      (by rw [aux_sym_10.aux_eq_lem_4168, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul aux_sym_6438)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (aux_sym_7974 (aux_sym_2765 hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, aux_sym_6589, mulVec_smul, aux_sym_6589, smul_smul, pow_two]))
  have aux_sym_8244 : ∀ s : F, (A.1 - s • (1 : aux_sym_5046 2 F)).det ≠ 0 := fun s e => h_step_27377 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (aux_sym_9867 aux_sym_6612 hA f) v0 aux_sym_6589
    have t := aux_sym_7706 e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.aux_lem_193).2 (Or.inr rfl)
    have e1 := aux_sym_10.aux_eq_lem_8999 γ.toAuxStruct77 c.aux_lem_193 (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (aux_mem_lem_2281 c.aux_lem_193 k trivial) (h1 hg)) (aux_mem_lem_2281 c.aux_lem_193 k trivial))
      (aux_sym_7974 (aux_sym_2765 (aux_sym_2765 d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, aux_sym_6589, mulVec_smul]))
  obtain ⟨B, aux_sym_8407, -⟩ := a1 1
  obtain ⟨y, y2, aux_sym_2778⟩ := (hS B).1 ((aux_sym_8265 S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, aux_sym_8244⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.aux_sym_1319 δ c hΛ (h1 y2) (aux_sym_7974 aux_sym_2778 (by simp [aux_sym_8407]))
  obtain ⟨t', t2, -, aux_sym_9222⟩ := aux_lem_10361 t1
  have aux_sym_6691 := mul_mem (h2 t2) y2
  have aux_sym_3389 : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := aux_eq_lem_6182 t1
    exact aux_sym_6612 (aux_sym_115 aux_sym_9412 h0 aux_sym_2778 aux_sym_8407 (by rw [e, aux_eq_lem_213, mul_one, diagonal_apply_ne _ aux_sym_9412]))
  rw [← mul_assoc, aux_sym_9222, one_mul] at aux_sym_6691
  by_cases a0 : a = 0
  · rw [a0, aux_eq_lem_213]; exact one_mem _
  have := mul_mem (mul_mem (h2 (aux_sym_10.subring_mem_lem_12 η (Units.mk0 _ (div_ne_zero a0 aux_sym_3389)))) aux_sym_6691) (h2 (aux_sym_10.subring_mem_lem_12 (-η) (Units.mk0 _ (div_ne_zero a0 aux_sym_3389))))
  rwa [aux_eq_lem_6558, mul_assoc, aux_sym_10.aux_eq_lem_1721, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ aux_sym_3389] at this

end aux_sym_6671.aux_sym_5566

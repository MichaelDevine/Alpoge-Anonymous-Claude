import Proofs.Matrix.MatrixLinearMapRingHom19
import Proofs.Matrix.MatrixSubmoduleRingHom7
import Proofs.Matrix.MatrixTraceLinearMap7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : AuxStruct24 l} {Ψ : Set (Fin l → ℤ)} {g g' u : aux_sym_5046 n R}

def aux_sym_261 (w : auxDef_3015 l) : aux_decl_845 l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def aux_sym_2739 : Submonoid (aux_sym_5046 n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, aux_sym_87 H w g ∧ aux_sym_261 w ∈ aux_sym_1475 H Λ}
  one_mem' := ⟨one_mem _, _, aux_sym_10.aux_lem_4425 (one_mem (T H ⊤)), one_mem (aux_sym_1475 H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem aux_sym_10568 : T H ⊤ ≤ aux_sym_2739 H R Λ := fun _ h => ⟨aux_lem_7219 h, _, aux_sym_10.aux_lem_4425 h, one_mem (aux_sym_1475 H Λ)⟩
theorem aux_mem_lem_2514 (c : AuxNs1361 H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (aux_mem_lem_2281 c.aux_sym_231 h trivial) (aux_mem_lem_2281 c.aux_lem_193 (c.aux_sym_191 ▸ neg_mem h) trivial)) (aux_mem_lem_2281 c.aux_sym_231 h trivial)
theorem aux_sym_8465.subring_eq_lem_2 (γ : aux_sym_8465 H R) {ω} (h : ω ∈ aux_sym_1475 H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, aux_sym_87 H w s ∧ aux_sym_261 w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, aux_sym_10.aux_lem_4425 (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.aux_sym_106 (γ.aux_sym_3150 c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, aux_mem_lem_2514 c h q (-1), _, aux_sym_10.aux_lem_12128 γ.toAuxStruct77 c hp (by rw [hq, one_mul]), rfl⟩
theorem aux_sym_8465.aux_eq_lem_9023 {k : Type} [Field k] {g : aux_sym_5046 n k} (γ : aux_sym_8465 H k) (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ s ∈ aux_sym_2739 H k Λ, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, g = u * s * u' := by
  have := aux_sym_10.AuxNs334 γ.toAuxStruct77 γ.aux_sym_8325 (Z := {z | ∃ s ∈ aux_sym_2739 H k Λ, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (aux_sym_10568 (aux_sym_10.aux_sym_10577 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi aux_sym_5336 e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, aux_sym_838⟩ := s2.pass γ.toAuxStruct77 s1 hi aux_sym_5336
  obtain ⟨j', d, e2, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := s2.pass γ.toAuxStruct77 s1 (aux_sym_10.aux_ne_zero_lem_1050 e hi) (aux_sym_10.aux_mem_lem_1490 e aux_sym_5336)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (aux_sym_10.aux_mem_lem_2095 p2 f (a := c * a) trivial) hu, rfl⟩, by rw [aux_eq_lem_213, one_mul, ← mul_assoc, aux_sym_838, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, aux_eq_lem_213, aux_eq_lem_213]⟩
  obtain ⟨m, η, o⟩ := γ.aux_sym_8325.aux_sym_3150 (aux_sym_10.aux_ne_zero_lem_1050 e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.aux_sym_106 (γ.aux_sym_3150 o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨aux_mem_lem_2514 o (aux_sym_10.aux_mem_lem_1490 e aux_sym_5336) (-(p * a)⁻¹) a, _, aux_sym_10.aux_lem_12128 γ.toAuxStruct77 o hp
    (by have := up.ne_zero; field_simp), aux_sym_5287 o (aux_sym_10.aux_mem_lem_1490 e aux_sym_5336)⟩ : _ ∈ aux_sym_2739 H k Λ) s0, _, mul_mem (aux_sym_10.aux_mem_lem_2095 aux_sym_1492
      (by have := hν i' p1 p2; rw [aux_sym_10.aux_eq_lem_16109 e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← aux_sym_4257]
  simp only [← mul_assoc, γ.aux_sym_9418 o.aux_sym_231, add_neg_cancel, aux_eq_lem_213, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.aux_sym_9418 o.aux_sym_231, neg_add_cancel, aux_eq_lem_213, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem aux_sym_6413 (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (aux_sym_10381 fun ν u _ _ => Submonoid.mem_comap.2 (aux_sym_10593 φ ν u ▸ aux_lem_7219 (aux_mem_lem_1549 ν trivial trivial)))
    (aux_sym_2393 fun i a b c _ => Submonoid.mem_comap.2 (aux_sym_1708 φ h2 i c ▸ aux_mem_lem_2281 a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem aux_le_lem_8155 : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := aux_sym_2393 fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, aux_mem_lem_1901 a b trivial, aux_sym_1708 φ h2 i c⟩
omit h2 in
theorem aux_sym_2474 [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := aux_sym_10381 fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, aux_mem_lem_1549 ν (u := v) trivial trivial, (aux_sym_10593 φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem aux_lem_1765 [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((aux_sym_2474 φ s).trans (Submonoid.monotone_map aux_lem_7219)) ((aux_le_lem_8155 φ h2 s).trans (Submonoid.monotone_map aux_le_lem_6528))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact aux_sym_10.aux_sym_6287 (Λ := ⊤) σ a b trivial c
section
variable (γ : AuxStruct77 H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem AuxStruct77.aux_sym_2804 (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ aux_sym_10408 H Λ ⊤ μ) : g * u * g' ∈ aux_sym_10408 H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ aux_sym_326 Λ μ 0, v + w ∈ aux_sym_326 Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.aux_sym_2245.2 ⟨((γ.aux_le_lem_5300 h).1.mul (γ.aux_sym_2245.1 hu).1).mul (γ.aux_le_lem_5300 h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact aux_mem_lem_1909 (aux_mem_lem_1909 (γ.aux_le_lem_5300 h).2 (γ.aux_sym_2245.1 hu).2 k) (γ.aux_le_lem_5300 h').2 fun v a w b => add_comm w v ▸ k w b v a
def AuxStruct77.aux_sym_5904 : Submonoid (aux_sym_5046 n R) where
  carrier := {g | ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, aux_sym_1112, aux_sym_9946⟩ := γ.aux_lem_3476 b
    exact ⟨_, mul_mem a (γ.aux_sym_2804 z b m1 aux_sym_1112 c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', aux_sym_9946, one_mul]⟩
theorem AuxStruct77.aux_eq_lem_5765 (h : g ∈ γ.aux_sym_5904 z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, aux_sym_1112, aux_sym_9946⟩ := γ.aux_lem_3476 b
  exact ⟨m, b, _, γ.aux_sym_2804 z m1 b aux_sym_9946 a, by rw [← mul_assoc, ← mul_assoc, aux_sym_1112, one_mul]⟩
theorem AuxStruct77.aux_mem_lem_222 (h : g ∈ G H Λ' ⊤) : g ∈ γ.aux_sym_5904 z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem AuxStruct77.aux_le_lem_4764 (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : aux_sym_10408 H Λ ⊤ ρ ≤ γ.aux_sym_5904 z :=
  aux_sym_2393 fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.aux_mem_lem_222 z (aux_mem_lem_2281 a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, aux_sym_10.aux_mem_lem_2095 b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R)
include γ δ
theorem aux_sym_8465.aux_decl_164 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H R Λ) (hs' : g' ∈ AuxStruct242 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.aux_sym_6874 φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem aux_sym_8465.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H R Λ) (hs' : g' ∈ AuxStruct242 H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_lem_1765 φ γ.two s h1
  obtain ⟨k', aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := γ.aux_lem_3476 aux_sym_5336
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.aux_decl_164 δ φ (fun a b => aux_sym_10.aux_sym_6287 (Λ := ⊤) γ.aux_sym_8325 a b trivial) (hm.mul (γ.aux_le_lem_5300 aux_sym_3657).1) (aux_sym_10.aux_eq_lem_16063 e aux_sym_4183)
    (aux_mem_lem_1909 hs (γ.aux_le_lem_5300 aux_sym_3657).2 (aux_sym_10.aux_mem_lem_19 Λ)) (aux_mem_lem_1909 (γ.aux_le_lem_5300 aux_sym_5336).2 hs' (aux_sym_10.aux_mem_lem_19 Λ)) (by rw [map_mul, ← aux_sym_5555, ← map_mul, aux_sym_9236, map_one])
  rw [← mul_one g, ← aux_sym_4183, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (aux_lem_27901 a) (aux_lem_7219 b)) (aux_lem_27901 c)) aux_sym_5336
theorem aux_sym_8465.aux_lem_28683 {w} (hg : g ∈ G H Λ ⊤) (h : aux_sym_87 H w g) (hw : aux_sym_261 w ∈ aux_sym_1475 H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, aux_sym_7098⟩ := γ.subring_eq_lem_2 hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun aux_sym_7098)
  obtain ⟨t, ht, rfl⟩ := δ.aux_decl_310 (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (aux_lem_12449 le_top hg) (aux_lem_12449 le_top s1) h s2
  exact mul_mem s1 (aux_lem_7219 ht)
theorem aux_sym_8465.aux_lem_17084 [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ (-ν), ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, ∃ m ∈ G H (aux_sym_1389 Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := γ.aux_sym_8325.refine ν
  have r : aux_sym_7723 H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, aux_sym_7098⟩, v, v1, e⟩ := γ'.aux_eq_lem_9023 r.aux_sym_191 r (aux_sym_6413 φ γ.two hg)
  have l := hl.map φ
  rw [aux_lem_25841, e, aux_lem_3076 (Or.inr (aux_mem_lem_1906 (γ'.aux_le_lem_4187 (fun a _ b => r2 a b.2) v1).2).2),
    aux_lem_3076 (Or.inl (aux_mem_lem_1906 (γ'.aux_le_lem_4187 (fun a _ b => aux_sym_1252 a b.2) u1).2).1)] at l
  have d : ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, aux_sym_9858, rfl⟩ := aux_lem_1765 φ γ.two sj (γ'.aux_lem_28683 (δ.map φ) s1 s2 (γ.aux_sym_8325.aux_le_lem_4798 r d aux_sym_7098 (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := aux_le_lem_8155 φ γ.two sj u1
  replace v1 := aux_le_lem_8155 φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', aux_sym_8753, aux_sym_10939, u4⟩ := γ.aux_lem_3476 (aux_lem_27901 u1)
  obtain ⟨t, t2, aux_sym_9222, aux_sym_8421⟩ := γ.aux_lem_3476 (mul_mem (aux_lem_12449 inf_le_left aux_sym_9858) (aux_lem_27901 v1))
  have g1 := mul_mem (mul_mem aux_sym_8753 hg) t2
  obtain ⟨g', g2, aux_sym_8244, -⟩ := γ.aux_lem_3476 g1
  obtain ⟨a, a1, b, aux_sym_8407, c, c1, f⟩ := γ.aux_decl_164 δ φ r1 (γ.aux_le_lem_5300 g1).1 aux_sym_8244 (γ.aux_le_lem_5300 g1).2 (γ.aux_le_lem_5300 g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, aux_sym_9222, map_one])
  have z : ∀ v ∈ aux_sym_1389 Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ aux_sym_1389 Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.aux_le_lem_4764 z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, aux_sym_2778, m, m1, y2⟩ := γ.aux_le_lem_4764 z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) aux_sym_1252 (mul_mem u1 a1)
  obtain ⟨m', aux_sym_1112, y', h_step_28263, aux_sym_9215⟩ := γ.aux_eq_lem_5765 z (mul_mem (mul_mem (γ.aux_mem_lem_222 z (mul_mem m1 (aux_lem_7219 aux_sym_8407))) (p c1)) (mul_mem (γ.aux_mem_lem_222 z aux_sym_9858) (p v1)))
  refine ⟨y, aux_sym_2778, y', h_step_28263, m', aux_sym_1112, ?_⟩
  rw [mul_assoc, ← aux_sym_9215, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, aux_sym_8421, mul_one,
    ← mul_assoc, aux_sym_10939, one_mul]
omit γ δ
theorem Std.aux_sym_9587 (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → aux_sym_8465 H R ∧ AuxNs1249 H R :=
  let ⟨c, a, _, b⟩ := σ.aux_sym_5889; let ⟨d, e⟩ := aux_sym_10.aux_lem_11270 σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem AuxNs646 : auxDef_10264 := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.aux_sym_9587
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.aux_sym_7269 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.aux_sym_8585 a b c.1 e⟩, fun _ => γ.aux_lem_17084 δ⟩

end aux_sym_6671.aux_sym_5566

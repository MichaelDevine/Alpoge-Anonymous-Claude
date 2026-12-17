import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs4428
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def aux_sym_3597 (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem eq_of_matrix_lem_768 (E x y z : Matrix ι ι R) (n : ℕ) : aux_sym_3597 E (x + n • y) z = aux_sym_3597 E x z + n * aux_sym_3597 E y z := by
  simp only [aux_sym_3597, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem eq_of_matrix_lem_681 (E x y z : Matrix ι ι R) (n : ℕ) : aux_sym_3597 E z (x + n • y) = aux_sym_3597 E z x + n * aux_sym_3597 E z y := by
  simp only [aux_sym_3597, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem trace_eq_of_matrix_lem_14 (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (aux_sym_364 R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem eq_of_matrix_lem_588 (E a b : Matrix ι ι ℤ) : ((aux_sym_3597 E a b : ℤ) : R) = aux_sym_3597 (aux_sym_364 R E) (aux_sym_364 R a) (aux_sym_364 R b) := by
  have e : aux_sym_364 R E.adjugate = (aux_sym_364 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (aux_sym_364 R E).det := (Int.castRingHom R).map_det E
  rw [aux_sym_3597, Int.cast_mul, d, trace_eq_of_matrix_lem_14, aux_sym_1428, aux_sym_1428, aux_sym_1428, e]
  rfl
theorem eq_of_matrix_lem_301 {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    aux_sym_3597 E (ρ * a * ρ') (ρ * b * ρ') = aux_sym_3597 E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have aux_sym_5336 : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have aux_sym_5555 : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) aux_sym_5336
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have aux_sym_3657 : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have aux_sym_9236 : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [aux_sym_3597, aux_sym_3597, aux_sym_3657, aux_sym_9236, aux_sym_5555, aux_sym_9236]
end form

open scoped MatrixOrder in
theorem lt_of_matrix_lem_10 {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < aux_sym_3597 E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [aux_sym_3597, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem aux_sym_35 {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {aux_sym_3505 : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < aux_sym_3597 E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, aux_sym_3505 a (a + 4 • b)) (inv : ∀ a a' b b', aux_sym_3505 a a' → aux_sym_3505 b b' → aux_sym_3597 E a' b' = aux_sym_3597 E a b) : ∀ a ∈ S, aux_sym_3505 a a := by
  have nn : ∀ a ∈ S, 0 ≤ aux_sym_3597 E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, aux_sym_3597]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, aux_sym_3597 E a a < n → aux_sym_3505 a a from fun a m => h ((aux_sym_3597 E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, aux_sym_9404, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b aux_sym_9404 z
    have aux_sym_1323 := inv _ _ _ _ r r
    have aux_sym_1492 := nn _ (S.add_mem m (S.nsmul_mem aux_sym_9404 2))
    rw [eq_of_matrix_lem_768, eq_of_matrix_lem_681, eq_of_matrix_lem_681] at aux_sym_1323 aux_sym_1492
    have aux_sym_4257 := inv _ _ _ _ r (ih b aux_sym_9404 (by push_cast at *; omega))
    rw [eq_of_matrix_lem_768] at aux_sym_4257
    push_cast at aux_sym_4257
    omega

def aux_sym_8663 : aux_sym_6885 →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp aux_sym_6885.subtype
theorem zmod_eq_of_matrix_lem_3 (a : Matrix ι ι ℤ) : aux_sym_8663.mapMatrix (aux_sym_364 aux_sym_6885 a) = aux_sym_364 (ZMod 4) a := by ext; simp
theorem inj (aux_sym_2648 : aux_sym_655) : Function.Injective (Int.cast : ℤ → aux_sym_6885) :=
  (injective_iff_map_eq_zero (Int.castRingHom aux_sym_6885)).2 fun b h => zero_dvd_iff.1 (aux_sym_2648.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : aux_sym_10109 Γ ι}
theorem aux_sym_341 (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem aux_sym_1112 (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem aux_sym_4255 (aux_sym_9307 : aux_sym_5787 L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, aux_sym_364 aux_sym_6885 a' = L.ρ s * aux_sym_364 aux_sym_6885 a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := aux_sym_9307 s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, aux_sym_341, Matrix.mul_one]⟩

theorem triv (aux_sym_2648 : aux_sym_655) (aux_sym_7347 : aux_sym_8266) {χ : Γ → aux_sym_6885} (aux_sym_5331 : aux_sym_7951 χ L) (aux_sym_9307 : aux_sym_5787 L L) {s : Γ} (hs : aux_sym_8663.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, aux_sym_364 aux_sym_6885 a = L.ρ s * aux_sym_364 aux_sym_6885 a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := aux_sym_5331
  have hs' : aux_sym_8663.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (aux_sym_8663.mapMatrix _), ← hs, ← map_mul, aux_sym_341, map_one, hs]
  refine aux_sym_35 (E := E) (aux_sym_3505 := fun a a' => aux_sym_364 aux_sym_6885 a' = L.ρ s * aux_sym_364 aux_sym_6885 a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj aux_sym_2648 ?_
  · have := lt_of_matrix_lem_10 pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← eq_of_matrix_lem_588] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := aux_sym_4255 aux_sym_9307 s a m
    have f := congrArg aux_sym_8663.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, zmod_eq_of_matrix_lem_3, zmod_eq_of_matrix_lem_3] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (aux_sym_7347 Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [eq_of_matrix_lem_588, eq_of_matrix_lem_588, p, q, eq_of_matrix_lem_301 (aux_sym_1112 s) (aux_sym_341 s) (hE s)]
end aux_sym_9716.P.AuxNs4428

open Matrix aux_sym_9716.P.AuxNs4428 in
theorem aux_sym_9716.P.aux_decl_264 (aux_sym_2648 : aux_sym_9716.aux_sym_655) (aux_sym_7347 : aux_sym_9716.aux_sym_8266) (h_step_5392 : aux_sym_9716.auxDef_3765) : aux_sym_9716.auxDef_9628 := by
  intro Γ ι _ _ _ L χ N Δ aux_sym_5331 aux_sym_9307 ⟨aux_sym_3759, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((aux_sym_8663.mapMatrix : Matrix ι ι aux_sym_6885 →+* _) : Matrix ι ι aux_sym_6885 →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * aux_sym_364 aux_sym_6885 a * L.ρ (s : Γ)⁻¹ = L.ρ t * aux_sym_364 aux_sym_6885 a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv aux_sym_2648 aux_sym_7347 aux_sym_5331 aux_sym_9307 (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos aux_sym_3759, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c aux_sym_9701 hc using fun g => aux_sym_4255 aux_sym_9307 (rep g) y my
  have aux_sym_9445 : aux_sym_364 aux_sym_6885 (∑ g, c g) = ∑ g, L.ρ (rep g) * aux_sym_364 aux_sym_6885 y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show aux_sym_364 aux_sym_6885 (∑ g, c g) = ∑ g, aux_sym_364 aux_sym_6885 (c g) from map_sum (Int.castRingHom aux_sym_6885).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => aux_sym_9701 g).1, fun t mt => ?_⟩, fun z aux_sym_7331 => ?_⟩
  · rw [aux_sym_9445, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, aux_sym_1112, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj aux_sym_2648 (by
    rw [trace_eq_of_matrix_lem_14, trace_eq_of_matrix_lem_14, aux_sym_1428, aux_sym_1428, hc, Matrix.mul_assoc, ← aux_sym_7331.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, aux_sym_1112, Matrix.one_mul])
  have h := hy z ⟨aux_sym_7331.1, fun s m => aux_sym_7331.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]

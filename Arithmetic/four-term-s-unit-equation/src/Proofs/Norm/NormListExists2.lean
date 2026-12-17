import Proofs.General.AuxEqLemmas40
import Proofs.Valuation.ValuationIdealRingHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

theorem aux_exists_lem_510 {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ h_step_51886, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * h_step_51886) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := AuxStruct302.aux_eq_lem_8974 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := AuxStruct302.aux_eq_lem_12525 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem AuxStruct114.eq_zero_of_list_lem_15 {κ : Type} [Field κ] {G : AuxStruct114 κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨AuxStruct114.H.aux_sym_135 (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((AuxStruct114.H.aux_sym_135 h.1).add (AuxStruct114.H.aux_decl_268.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxStruct114.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨aux_sym_8407, h3 aux_sym_6691⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t
theorem aux_sym_10149.aux_sym_8340 {c f g : aux_sym_3833 K t} (h : aux_sym_10149 c) (h0 : c ≠ 0) (a : aux_sym_6 (c * f) ≤ aux_sym_6 (c * g)) : aux_sym_6 f ≤ aux_sym_6 g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem aux_sym_10149.aux_lem_32471 {c f g : aux_sym_3833 K t} (h : aux_sym_10149 c) (a : aux_sym_6 f ≤ aux_sym_6 g) : aux_sym_6 (c * f) ≤ aux_sym_6 (c * g) := by
  rw [h.aux_lem_30898, h.aux_lem_30898]; exact mul_le_mul_of_nonneg_left a (aux_sym_3290 _)
theorem aux_sym_10149.aux_decl_215 {c : aux_sym_3833 K t} (h : aux_sym_10149 c) (h1 : aux_sym_6 c = 1) (g : aux_sym_3833 K t) : aux_sym_6 (c * g) = aux_sym_6 g := by rw [h.aux_lem_30898, h1, one_mul]
theorem aux_sym_190.aux_sym_2761 (C : aux_sym_190 K t) {μ a b ρ aux_sym_4986 c0 aux_sym_10046 aux_sym_3929 h_step_36088 x1 aux_sym_619 xz : aux_sym_3833 K t} (aux_sym_1713 : aux_sym_10149 μ) (aux_sym_3731 : μ ≠ 0) (hμ : aux_sym_6 μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : aux_sym_6 (a - (1 + T)) < 1) (hb : aux_sym_6 (b - (1 + T)) < 1)
    (h_step_21241 : aux_sym_10149 aux_sym_4986) (h0 : aux_sym_10149 c0) (h4 : aux_sym_10149 aux_sym_10046) (h5 : aux_sym_10149 aux_sym_3929) (aux_sym_10106 : aux_sym_10149 h_step_36088) (h1 : aux_sym_10149 x1) (h2 : aux_sym_10149 aux_sym_619) (h3 : aux_sym_10149 xz)
    (h : aux_sym_6 (aux_sym_4986 * T ^ 8 + c0 + aux_sym_10046 * T ^ 4 + aux_sym_3929 * (C.x * T ^ 5) + h_step_36088 * (C.z * T ^ 6) + x1 * (C.x * T) +
      aux_sym_619 * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ aux_sym_6 (μ * ρ)) :
    aux_sym_6 aux_sym_4986 ≤ aux_sym_6 ρ ∧ aux_sym_6 c0 ≤ aux_sym_6 ρ ∧ aux_sym_6 aux_sym_3929 ≤ aux_sym_6 ρ ∧ aux_sym_6 aux_sym_619 ≤ aux_sym_6 ρ ∧ aux_sym_6 xz ≤ aux_sym_6 ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7]
  have key := fun i => (sum_le_lem_428 R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have aux_sym_8407 := (AuxStruct114.eq_zero_of_list_lem_15 (R.aux_sym_2812 R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at aux_sym_8407
      obtain ⟨aux_sym_8407, aux_sym_4226, aux_sym_9087, aux_sym_3940, aux_sym_6691, -, aux_sym_5404, aux_sym_7089, aux_sym_3389, -⟩ := aux_sym_8407
      exact all aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 (by rwa [aux_sym_4226, zero_add] at aux_sym_3940))
    ![aux_sym_4986, c0, aux_sym_10046 + xz, h_step_36088 + aux_sym_3929, aux_sym_619 + x1, μ * aux_sym_3929, μ * x1, μ * xz]
    (all h_step_21241 h0 (h4.add h3) (aux_sym_10106.add h5) (h2.add h1) (aux_sym_1713.mul h5) (aux_sym_1713.mul h1) (aux_sym_1713.mul h3)) i).trans
    ((congrArg aux_sym_6 (by
      rw [Fin.sum_univ_eight]
      show aux_sym_4986 * T ^ 8 + c0 * 1 + (aux_sym_10046 + xz) * T ^ 4 + (h_step_36088 + aux_sym_3929) * (C.z * T ^ 6) + (aux_sym_619 + x1) * (C.z * T ^ 2) +
        μ * aux_sym_3929 * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have aux_sym_9236 : aux_sym_6 (aux_sym_619 + x1) ≤ aux_sym_6 (μ * ρ) := key 4
  exact ⟨(key 0).trans (aux_le_lem_6008 _ _), (key 1).trans (aux_le_lem_6008 _ _), aux_sym_1713.aux_sym_8340 aux_sym_3731 (key 5),
    (congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_8268 (aux_sym_9236.trans (aux_le_lem_6008 _ _)) (aux_sym_1713.aux_sym_8340 aux_sym_3731 (key 6))), aux_sym_1713.aux_sym_8340 aux_sym_3731 (key 7)⟩
theorem aux_lem_28265 {c : aux_sym_3833 K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : aux_sym_6 c = 1 :=
  (pow_eq_one_iff_of_nonneg (aux_sym_3290 c) hn).1 (by rw [← aux_lem_21375, h, aux_eq_lem_4886])
theorem aux_sym_190.aux_sym_2160 (C : aux_sym_190 K t) {u c r : aux_sym_3833 K t} (aux_sym_1945 : aux_sym_10149 u) (cc : aux_sym_10149 c) (h1 : aux_sym_6 c = 1)
    (h : aux_sym_6 (u ^ 2 - c ^ 2) ≤ aux_sym_6 (2 * r)) : ∃ d, aux_sym_10149 d ∧ d ^ 2 = c ^ 2 ∧ aux_sym_6 (u - d) ≤ aux_sym_6 r := by
  have key : ∀ d, aux_sym_10149 d → d ^ 2 = c ^ 2 → aux_sym_6 (2 : aux_sym_3833 K t) ≤ aux_sym_6 (u + d) → aux_sym_6 (u - d) ≤ aux_sym_6 r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (aux_sym_1945.add cd).aux_lem_30898, (aux_sym_10149.aux_sym_121 2).aux_lem_30898] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (aux_sym_3290 _)).trans h) (aux_sym_10510 C.aux_sym_2390)
  rcases le_or_gt (aux_sym_6 (2 : aux_sym_3833 K t)) (aux_sym_6 (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.aux_sym_191, neg_sq c, key _ cc.aux_sym_191 (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := aux_lt_lem_538 b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.aux_decl_215 h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem aux_sym_190.zeta (C : aux_sym_190 K t) {w k : aux_sym_3833 K t} (h2 : w ^ 8 = 2) (aux_sym_3549 : aux_sym_10149 k) (h : aux_sym_6 (k ^ 4 + 1) ≤ aux_sym_6 (w ^ 27)) :
    ∃ z, aux_sym_10149 z ∧ z ^ 8 = -1 ∧ aux_sym_6 (k ^ 2 - z ^ 4) ≤ aux_sym_6 (w ^ 19) ∧ aux_sym_6 (k - z ^ 2) ≤ aux_sym_6 (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (aux_sym_10149.aux_sym_62.aux_sym_191 : aux_sym_10149 (-1 : aux_sym_3833 K t)).aux_sym_196 two_pos
  obtain ⟨i', ci', e1, aux_sym_8407⟩ := C.aux_sym_2160 (r := w ^ 19) (aux_sym_3549.pow 2) ci (aux_lem_28265 four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg aux_sym_6 (by linear_combination -hi)).trans_le h).trans_eq (congrArg aux_sym_6 (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, aux_sym_4629, rfl⟩ := ci'.aux_sym_196 two_pos
  rw [hi] at e1
  obtain ⟨j', aux_sym_539, e2, aux_sym_6691⟩ := C.aux_sym_2160 (r := w ^ 11) aux_sym_3549 aux_sym_4629
    (aux_lem_28265 (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (aux_sym_8407.trans_eq (congrArg aux_sym_6 (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, aux_sym_7755, rfl⟩ := aux_sym_539.aux_sym_196 two_pos
  exact ⟨z, aux_sym_7755, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg aux_sym_6 (by linear_combination -e2)).trans_le aux_sym_8407, aux_sym_6691⟩
theorem aux_sym_190.aux_sym_6069 (C : aux_sym_190 K t) {μ a b w p q k l r s : aux_sym_3833 K t} (aux_sym_1713 : aux_sym_10149 μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : aux_sym_6 (a - (1 + T)) < 1) (hb : aux_sym_6 (b - (1 + T)) < 1) (aux_sym_4323 : aux_sym_10149 w) (h2 : w ^ 8 = 2) (h_step_53767 : aux_sym_6 μ = aux_sym_6 w) (cp : aux_sym_10149 p)
    (aux_sym_8218 : aux_sym_10149 q) (aux_sym_3549 : aux_sym_10149 k) (cl : aux_sym_10149 l) (aux_sym_10535 : aux_sym_6 p = 1) (aux_sym_8639 : aux_sym_6 q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ aux_sym_7014 aux_sym_619 al e1 e2, aux_sym_10149 aux_sym_7014 ∧ aux_sym_10149 aux_sym_619 ∧ aux_sym_10149 al ∧ aux_sym_10149 e1 ∧ aux_sym_10149 e2 ∧ aux_sym_7014 ^ 8 = -1 ∧ aux_sym_619 ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      aux_sym_6 (al * e1) < aux_sym_6 (2 : aux_sym_3833 K t) ∧ aux_sym_6 (al * e2) < aux_sym_6 (2 : aux_sym_3833 K t) ∧
      aux_sym_6 (C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * aux_sym_619) - e1 * (C.z * aux_sym_619)) < aux_sym_6 (2 * al) ∧
      aux_sym_6 (C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (aux_sym_7014 * T)) - e2 * (C.x * (aux_sym_7014 * T))) < aux_sym_6 (2 * al) := by
  have aux_sym_6643 : w ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using h2.symm)
  have hw : aux_sym_6 w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← aux_lem_21375, h2, C.aux_sym_6544]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have aux_sym_8599 : aux_sym_10149 X := by rw [hX]; cn
  have aux_sym_2906 : aux_sym_10149 Y := by rw [hY]; cn
  have aux_sym_10316 : aux_sym_10149 D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, h_step_51886, e⟩ := aux_exists_lem_510 h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : aux_sym_3833 K t} (i j n : ℕ) (y : aux_sym_3833 K t), aux_sym_6 x ≤ aux_sym_6 (w ^ i) → n ≤ j + i → aux_sym_6 (w ^ j * x * y) ≤ aux_sym_6 (w ^ n) :=
    fun i j n y h hn => ((aux_le_lem_6500 _ _).trans ((aux_sym_4323.pow j).aux_lem_32471 h)).trans (by
      rw [← pow_add, aux_lem_21375, aux_lem_21375]; exact pow_le_pow_of_le_one (aux_sym_3290 _) hw.le hn)
  have z0 : ∀ x : aux_sym_3833 K t, aux_sym_6 x ≤ aux_sym_6 (w ^ 0) := fun x => by rw [pow_zero, aux_eq_lem_4886]; exact aux_lem_8509 x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → aux_sym_6 X ≤ aux_sym_6 (w ^ i) → aux_sym_6 Y ≤ aux_sym_6 (w ^ i) →
      aux_sym_6 D ≤ aux_sym_6 (w ^ j) → aux_sym_6 X ≤ aux_sym_6 (w ^ (n + 8)) ∧ aux_sym_6 Y ≤ aux_sym_6 (w ^ (n + 8)) ∧ aux_sym_6 D ≤ aux_sym_6 (w ^ n) ∧
        aux_sym_6 (k ^ 4 + 1) ≤ aux_sym_6 (w ^ (n + 16)) ∧ aux_sym_6 (l ^ 4 + 1) ≤ aux_sym_6 (w ^ (n + 16)) := fun i j n a1 a2 a3 aux_sym_768 aux_sym_4699 aux_sym_879 => by
    obtain ⟨h_step_40029, aux_sym_3389, aux_sym_7089, aux_sym_6691, aux_sym_5404⟩ := C.aux_sym_2761 (ρ := w ^ (n + 24)) aux_sym_1713 (aux_ne_zero_lem_888 ((aux_sym_10510 aux_sym_6643).trans_eq h_step_53767.symm)) (h_step_53767.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg aux_sym_6 e).trans_le (by
        rw [aux_eq_lem_9090, aux_sym_1713.aux_lem_30898, h_step_53767, ← aux_sym_4323.aux_lem_30898, ← pow_succ']
        exact (congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 (aux_lem_11114 (aux_lem_11114 (mono i 26 _ W₁ aux_sym_4699 a1) (mono i 26 _ W₂ aux_sym_768 a1))
          (mono j 34 _ W₃ aux_sym_879 a2)) (mono 0 36 _ 1 (z0 h_step_51886) a3))))
    rw [aux_eq_lem_9090, mul_assoc, cp.aux_decl_215 aux_sym_10535, aux_sym_8218.aux_decl_215 aux_sym_8639, add_comm n, pow_add] at aux_sym_5404
    replace aux_sym_5404 := (aux_sym_4323.pow 24).aux_sym_8340 (pow_ne_zero _ aux_sym_6643) aux_sym_5404
    rw [aux_eq_lem_9090, aux_sym_8218.aux_decl_215 aux_sym_8639, show n + 24 = 14 + (n + 10) by ring, pow_add] at aux_sym_7089
    rw [cp.aux_decl_215 aux_sym_10535, show n + 24 = 14 + (n + 10) by ring, pow_add] at aux_sym_6691
    have c1 : aux_sym_6 Y ≤ aux_sym_6 (w ^ (n + 8)) := (((cp.pow 2).aux_decl_215 (by rw [aux_lem_21375, aux_sym_10535, one_pow]) Y).symm.trans
      (congrArg aux_sym_6 (by ring))).trans_le (aux_lem_11114 (mono _ 0 _ 1 ((aux_sym_4323.pow 14).aux_sym_8340 (pow_ne_zero _ aux_sym_6643) aux_sym_7089) (by omega))
        (mono n 8 _ k aux_sym_5404 (by omega)))
    have aux_sym_10146 : aux_sym_6 X ≤ aux_sym_6 (w ^ (n + 8)) := (((aux_sym_8218.pow 2).aux_decl_215 (by rw [aux_lem_21375, aux_sym_8639, one_pow]) X).symm.trans
      (congrArg aux_sym_6 (by ring))).trans_le (aux_le_lem_8268 (mono _ 0 _ 1 ((aux_sym_4323.pow 14).aux_sym_8340 (pow_ne_zero _ aux_sym_6643) aux_sym_6691) (by omega))
        (mono n 8 _ l aux_sym_5404 (by omega)))
    rw [aux_eq_lem_9090] at h_step_40029
    exact ⟨aux_sym_10146, c1, aux_sym_5404,
      (congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_8268 (mono _ 0 _ 1 h_step_40029 (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_8268 (mono _ 0 _ 1 aux_sym_3389 (by omega)) (mono _ 8 _ (l ^ 2) aux_sym_10146 (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, aux_sym_6438, aux_sym_6135⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨aux_sym_7014, c1, e1, -, aux_sym_8407⟩ := C.zeta h2 aux_sym_3549 aux_sym_6438
  obtain ⟨aux_sym_619, aux_sym_10146, e2, aux_sym_6691, aux_sym_5404⟩ := C.zeta h2 cl aux_sym_6135
  obtain ⟨ε, h_step_53079, aux_sym_7858, aux_sym_9087⟩ := C.aux_sym_2160 (u := (p * aux_sym_619 ^ 7) ^ 2) (r := w ^ 11) (by cn) aux_sym_10149.aux_sym_62 aux_eq_lem_4886
    (((congrArg aux_sym_6 (by linear_combination (aux_sym_619 ^ 8 - 1) * (aux_sym_619 ^ 16 + 1) * e2 - aux_sym_619 ^ 28 * hX)).trans_le
      ((aux_le_lem_6008 (aux_sym_619 ^ 28) _).trans (aux_lem_11114 a1 aux_sym_6691))).trans_eq (congrArg aux_sym_6 (by linear_combination w ^ 11 * h2)))
  have aux_sym_7089 : aux_sym_6 ((q * aux_sym_7014 ^ 7) ^ 2 - ε) ≤ aux_sym_6 (w ^ 11) := (congrArg aux_sym_6 (by
      linear_combination p ^ 2 * aux_sym_619 ^ 14 * (aux_sym_7014 ^ 8 - 1) * e1 - q ^ 2 * aux_sym_7014 ^ 14 * (aux_sym_619 ^ 8 - 1) * e2 +
        (aux_sym_7014 * aux_sym_619) ^ 14 * hD)).trans_le (aux_le_lem_8268 aux_sym_9087 ((aux_le_lem_6008 ((aux_sym_7014 * aux_sym_619) ^ 14) _).trans
      (aux_lem_11114 (aux_le_lem_8268 a3 ((aux_le_lem_6500 _ (p ^ 2)).trans aux_sym_8407)) ((aux_le_lem_6500 _ (q ^ 2)).trans aux_sym_5404))))
  obtain ⟨η, aux_sym_9547, rfl⟩ := h_step_53079.aux_sym_196 two_pos
  have h_step_55537 : aux_sym_6 η = 1 := aux_lem_28265 four_ne_zero (by linear_combination aux_sym_7858)
  have lt : ∀ i j, i < j → aux_sym_6 (w ^ j) < aux_sym_6 (w ^ i) := fun i j h => by
    rw [aux_lem_21375, aux_lem_21375]; exact pow_lt_pow_right_of_lt_one₀ (aux_sym_10510 aux_sym_6643) hw h
  have fin : ∀ {P : aux_sym_3833 K t}, aux_sym_6 (P ^ 2 - η ^ 2) ≤ aux_sym_6 (w ^ 11) → aux_sym_6 (w ^ 2 * η * (w ^ 2 * (-P - η))) < aux_sym_6 (2 : aux_sym_3833 K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : aux_sym_6 (-P - η) < 1 := (aux_lt_lem_31 (g := w ^ 0) ((congrArg aux_sym_6 e).trans_lt ((aux_lt_lem_538 (h.trans_lt (lt 0 11 (by omega)))
      ((aux_le_lem_6500 _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg aux_sym_6 (by ring))))).trans_le (aux_lem_8509 _)
    have f2 : aux_sym_6 (-P - η) < aux_sym_6 (w ^ 4) := aux_lt_lem_31 ((congrArg aux_sym_6 e).trans_lt ((aux_lt_lem_538 (h.trans_lt (lt 8 11 (by omega)))
      ((aux_sym_4323.pow 8).aux_sym_117 (pow_ne_zero _ aux_sym_6643) ((aux_le_lem_6008 _ _).trans_lt f1))).trans_eq (congrArg aux_sym_6 (by ring))))
    exact ((congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_6008 η _)).trans_lt (((aux_sym_4323.pow 4).up (pow_ne_zero _ aux_sym_6643) f2).trans_eq
      (congrArg aux_sym_6 (by linear_combination h2)))
  have h_step_132 : aux_sym_6 (w ^ 10) = aux_sym_6 (2 * (w ^ 2 * η)) := (aux_sym_9547.aux_decl_215 h_step_55537 _).symm.trans
    (congrArg aux_sym_6 (by linear_combination w ^ 2 * η * h2))
  refine ⟨aux_sym_7014, aux_sym_619, w ^ 2 * η, w ^ 2 * (-(p * aux_sym_619 ^ 7) - η), w ^ 2 * (-(q * aux_sym_7014 ^ 7) - η), c1, aux_sym_10146,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * aux_sym_7858 + h2,
    fin aux_sym_9087, fin aux_sym_7089, ?_, ?_⟩
  · exact ((congrArg aux_sym_6 (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (aux_lt_lem_538
      ((aux_le_lem_6500 _ r).trans_lt (lt 10 14 (by omega))) (((aux_le_lem_6500 _ (T ^ 2)).trans aux_sym_8407).trans_lt (lt 10 11 (by omega))))).trans_eq h_step_132
  · exact ((congrArg aux_sym_6 (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (aux_lt_lem_538
      ((aux_le_lem_6500 _ s).trans_lt (lt 10 14 (by omega))) (aux_sym_5404.trans_lt (lt 10 11 (by omega))))).trans_eq h_step_132

end aux_sym_5167.AuxNs1900

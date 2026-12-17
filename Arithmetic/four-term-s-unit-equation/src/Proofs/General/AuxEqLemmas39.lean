import Proofs.Valuation.ValuationSubfieldDefs

namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

namespace AuxStruct114
variable {κ : Type} [Field κ] {G : AuxStruct114 κ} {t S x : κ} {k : ℕ}

theorem aux_eq_lem_7162 (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem aux_iff_lem_1160 (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, aux_eq_lem_7162, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem aux_lem_20264 (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem aux_eq_lem_16182 (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (aux_lem_20264 ht hS) ((aux_iff_lem_1160 hS).1 hα) ((aux_iff_lem_1160 hS).1 hβ) (by rw [e, ← hS]; ring)

theorem aux_decl_483 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.aux_sym_135 hm).mul H.aux_decl_268)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := aux_sym_1247 ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := aux_eq_lem_16182 ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem aux_sym_5024 (hS : S ^ 2 = t) {q₁ q₂ m1 aux_sym_1112 a1 aux_sym_8407 a2 aux_sym_6691 aux_sym_1348 Y aux_sym_489 : κ} (h1 : G.H S 1 a1) (h_step_48525 : G.H S 1 aux_sym_8407)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 aux_sym_6691) (c1 : m1 ∈ G.C) (c2 : aux_sym_1112 ∈ G.C) (aux_sym_10316 : aux_sym_1348 ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 aux_sym_489)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + aux_sym_8407) (e2 : q₂ = aux_sym_1112 * S ^ 2 + S ^ 3 * a2 + aux_sym_6691)
    (e : t * (aux_sym_1348 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + aux_sym_489) :
    ∃ n1 ∈ G.C, ∃ aux_sym_6544 ∈ G.C, aux_sym_1348 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + aux_sym_8407 + aux_sym_1112 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * aux_sym_6691 +
      S ^ 4 * aux_sym_8407 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + aux_sym_6544 := by
  have aux_sym_2423 : G.H S 6 Y := (aux_iff_lem_1160 hS).1 hY
  have h_step_46947 : G.H S 6 aux_sym_489 := (aux_iff_lem_1160 hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = aux_sym_1348 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + aux_sym_8407 + aux_sym_1112 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * aux_sym_6691 +
      S ^ 4 * aux_sym_8407 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = aux_sym_489 + aux_sym_1112 ^ 2 * S ^ 6 + S ^ 2 * aux_sym_6691 ^ 2 := ⟨_, rfl⟩
  have aux_sym_10767 : G.H S 8 P := by rw [hP]; hh
  have h_step_22266 : G.H S 6 U := by rw [hU]; hh
  have h_step_43406 : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * aux_sym_8407 + S ^ 12 * aux_sym_8407 * m1 + S ^ 7 * a2 * aux_sym_1112 + S ^ 5 * a2 * aux_sym_6691 + S ^ 4 * aux_sym_6691 * aux_sym_1112 - aux_sym_489) * G.two
  have hn1 : U ∈ G.C := (aux_lem_114 (n := 14) (j := 0) (aux_sym_1867 14) h_step_22266 (by hh) key.symm).toC
  have aux_sym_10544 : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have aux_sym_883 : G.H S 8 (P + S ^ 8 * U) := (aux_sym_10767.add ((H.aux_decl_268.pow 8).mul (H.aux_sym_135 hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (aux_lem_114 (n := 6) (j := 0) (aux_sym_1867 6) aux_sym_883 h_step_43406 aux_sym_10544).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem aux_sym_3699 (ht : S ∉ G.C) {m1 aux_sym_1112 a1 aux_sym_8407 a2 aux_sym_6691 aux_sym_1348 n1 aux_sym_6544 : κ} (h1 : G.H S 1 a1) (h_step_48525 : G.H S 1 aux_sym_8407)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 aux_sym_6691) (c1 : m1 ∈ G.C) (c2 : aux_sym_1112 ∈ G.C) (aux_sym_10316 : aux_sym_1348 ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : aux_sym_6544 ∈ G.C)
    (e : aux_sym_1348 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + aux_sym_8407 + aux_sym_1112 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * aux_sym_6691 +
      S ^ 4 * aux_sym_8407 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + aux_sym_6544) :
    aux_sym_8407 = aux_sym_6544 ∧ a2 = n1 * S ∧ m1 = 0 ∧ aux_sym_1112 = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ aux_sym_6691 = j + aux_sym_1348 + n1 ^ 2 + aux_sym_6544 ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = aux_sym_1348 * S ^ 2 + m1 + S * a1 + aux_sym_1112 * S ^ 4 + S ^ 5 * a2 + S ^ 2 * aux_sym_6691 + S ^ 2 * aux_sym_8407 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have aux_sym_533 : G.H S 6 R := by rw [hR]; hh
  have aux_sym_3783 : aux_sym_8407 + aux_sym_6544 = S ^ 2 * R := by rw [hR]; linear_combination -e + (aux_sym_8407 - n1 * S ^ 8) * two
  have gb : G.H S 1 (aux_sym_8407 + aux_sym_6544) := by hh
  have aux_sym_7579 := aux_sym_256 ht (aux_sym_1867 2) aux_sym_533 gb aux_sym_3783 (by norm_num)
  have hb1 : aux_sym_8407 = aux_sym_6544 := by linear_combination aux_sym_3783 + S ^ 2 * aux_sym_7579 - aux_sym_6544 * two
  have aux_sym_7377 : aux_sym_1348 * S ^ 2 + m1 + S * a1 + aux_sym_1112 * S ^ 4 + S ^ 5 * a2 + S ^ 2 * aux_sym_6691 + S ^ 2 * aux_sym_6544 ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact aux_sym_7579
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have h_step_45397 : G.H S 1 g := by rw [hg]; hh
  have e2 : aux_sym_1348 * S ^ 2 + m1 + S * a1 + aux_sym_1112 * S ^ 4 + S ^ 2 * aux_sym_6691 + S ^ 2 * aux_sym_6544 ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination aux_sym_7377 + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have h_step_26684 : G.H S 4 (aux_sym_1348 * S ^ 2 + m1 + S * a1 + aux_sym_1112 * S ^ 4 + S ^ 2 * aux_sym_6691 + S ^ 2 * aux_sym_6544 ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have aux_sym_6713 := aux_sym_256 ht (aux_sym_1867 5) h_step_45397 h_step_26684 e2 (by norm_num)
  have aux_sym_2090 : a2 = n1 * S := by linear_combination -hg + aux_sym_6713 - n1 * S * two
  have aux_sym_9618 : aux_sym_1348 * S ^ 2 + m1 + S * a1 + aux_sym_1112 * S ^ 4 + S ^ 2 * aux_sym_6691 + S ^ 2 * aux_sym_6544 ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * aux_sym_6713
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + aux_sym_1112 * S ^ 3 + S * (aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have aux_sym_3776 : G.H S 4 X := by rw [hX]; hh
  have aux_sym_7858 : m1 = S * X := by
    rw [hX]; linear_combination aux_sym_9618 - (S * a1 + aux_sym_1112 * S ^ 4 + S ^ 2 * (aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, aux_sym_2679⟩ := zero' ht c1 aux_sym_3776 aux_sym_7858
  obtain ⟨Z, h_step_38057⟩ : ∃ Z, Z = aux_sym_1112 * S ^ 2 + aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have aux_sym_2350 : G.H S 2 Z := by rw [h_step_38057]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [h_step_38057]; linear_combination aux_sym_2679 - hX - (aux_sym_1112 * S ^ 3 + S * (aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2)) * two
  have aux_sym_5944 : Z ∈ G.C := (aux_lem_114 (n := 1) (j := 0) (aux_sym_1867 1) aux_sym_2350 h1 eZ).toC
  have h_step_35953 : Z + aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2 = S ^ 2 * aux_sym_1112 := by
    linear_combination h_step_38057 + (aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2) * two
  have aux_sym_3884 : G.H S 1 (Z + aux_sym_1348 + aux_sym_6691 + aux_sym_6544 ^ 2 + n1 ^ 2) :=
    ((((H.aux_sym_135 aux_sym_5944).add (H.aux_sym_135 aux_sym_10316)).add h2').add ((H.aux_sym_135 d2).pow 2) |>.add ((H.aux_sym_135 d1).pow 2)).mono (by norm_num)
  have aux_sym_3668 := aux_sym_256 ht (aux_sym_1867 2) (H.aux_sym_135 c2) aux_sym_3884 h_step_35953 (by norm_num)
  exact ⟨hb1, aux_sym_2090, hm1, aux_sym_3668, Z, aux_sym_5944, by linear_combination eZ,
    by linear_combination -h_step_38057 - S ^ 2 * aux_sym_3668 - (aux_sym_1348 + n1 ^ 2 + aux_sym_6544 ^ 2) * two⟩

theorem aux_eq_lem_1710 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 aux_sym_1112 aux_sym_1348 y₁ h_step_11537 y₂ y₂' Y aux_sym_489 : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : aux_sym_1112 ∈ G.C) (aux_sym_10316 : aux_sym_1348 ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 h_step_11537) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 aux_sym_489)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + h_step_11537) (b₂ : (q₂ + aux_sym_1112 * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (aux_sym_1348 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + aux_sym_489) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ aux_sym_6544 ∈ G.C, q₁ = j * t ^ 2 + aux_sym_6544 ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, aux_sym_8407, h1, h_step_48525, e1⟩ := aux_decl_483 ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, aux_sym_6691, h2, h2', e2⟩ := aux_decl_483 ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, aux_sym_6544, d2, E⟩ := aux_sym_5024 hS h1 h_step_48525 h2 h2' c1 c2 aux_sym_10316 hY hY' e1 e2 e
  obtain ⟨hb1, aux_sym_2090, hm1, aux_sym_3668, j, hj, aux_sym_4153, hb2⟩ := aux_sym_3699 (aux_lem_20264 ht hS) h1 h_step_48525 h2 h2' c1 c2 aux_sym_10316 d1 d2 E
  refine ⟨j, hj, j + aux_sym_1348 + n1 ^ 2 + aux_sym_6544 ^ 2, ?_, n1, d1, aux_sym_6544, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj aux_sym_10316) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, aux_sym_4153, hb1]; ring
  · rw [e2, ← hS, aux_sym_3668, aux_sym_2090, hb2]; ring
end AuxStruct114

end aux_sym_5167.AuxNs1900

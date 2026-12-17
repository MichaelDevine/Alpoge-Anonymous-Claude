import Proofs.Scheme.SchemeValuationDerivationEq

namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

namespace AuxStruct114
variable {κ : Type} [Field κ] {G : AuxStruct114 κ} {t : κ}

theorem aux_sym_3490 {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ aux_sym_6544 ∈ G.C, X = n1 * t ^ 4 + aux_sym_6544 := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.aux_decl_268.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := aux_lem_114 (n := 3) (j := 0) (aux_sym_1867 3) g1 hy' e1
  have aux_sym_7858 : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := aux_lem_114 (n := 4) (j := 0) (aux_sym_1867 4) hy ((hX.add h0).mono (by norm_num)) aux_sym_7858
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem aux_eq_lem_10509 {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (aux_sym_4352 : G.H t 2 r2) (aux_sym_1713 : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ aux_sym_6544 ∈ G.C, r1 = j * t ^ 2 + aux_sym_6544 ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have aux_sym_3776 : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.aux_sym_135 aux_sym_1713).mul (H.aux_decl_268.pow 2)).add hr1).add ((H.aux_decl_268.pow 2).mul aux_sym_4352)).mono (by norm_num)
  obtain ⟨n1, d1, aux_sym_6544, d2, aux_sym_4936⟩ := aux_sym_3490 aux_sym_3776 hy hy' e
  have e1 : r1 + aux_sym_6544 = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination aux_sym_4936 + (aux_sym_6544 - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.aux_sym_135 d1).mul (H.aux_decl_268.pow 2)).add aux_sym_4352).add (H.aux_sym_135 aux_sym_1713)).mono (by norm_num)
  have hj := (aux_lem_114 (n := 2) (j := 0) (aux_sym_1867 2) g2 ((hr1.add (H.aux_sym_135 d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, aux_sym_6544, d2, by linear_combination e1 - aux_sym_6544 * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end AuxStruct114

theorem aux_lem_20675 (p q : ℝ) : aux_sym_326 p * aux_sym_326 q = aux_sym_326 (p + q) := by
  unfold aux_sym_326; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

namespace aux_sym_190
variable (C : aux_sym_190 K t)
include C

theorem aux_exists_lem_85 {k₀ k k' : A} (c0 : aux_sym_10149 k₀) (aux_sym_3549 : aux_sym_10149 k) (h_step_25497 : aux_sym_10149 k') :
    ∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  have gp := C.gp
  have aux_sym_8704 := C.aux_sym_8704
  have aux_sym_2925 := C.aux_sym_2925
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.aux_sym_246

theorem aux_exists_lem_568 {k₀ k k' : A} (c0 : aux_sym_10149 k₀) (aux_sym_3549 : aux_sym_10149 k) (h_step_25497 : aux_sym_10149 k') :
    ∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  have gp := C.gp
  have aux_sym_8704 := C.aux_sym_8704
  have aux_sym_2925 := C.aux_sym_2925
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.aux_sym_246 + k₀ * C.x * C.z * C.eq

theorem aux_decl_302 (k₀ k k' : A) (h1 : aux_sym_6 (C.z ^ 8 - k * T ^ 8 - k') ≤ aux_sym_326 (7 / 4)) (h2 : aux_sym_6 (C.p - k₀ * C.x * C.z) ≤ aux_sym_326 (3 / 2)) :
    aux_sym_6 (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ aux_sym_326 (13 / 4) := by
  rw [aux_eq_lem_9090]
  calc _ ≤ _ := aux_lem_30898 _ _
    _ ≤ aux_sym_326 (7 / 4) * aux_sym_326 (3 / 2) := mul_le_mul h1 h2 (aux_sym_3290 _) (aux_lt_lem_1122 _).le
    _ = aux_sym_326 (13 / 4) := by rw [aux_lem_20675]; norm_num

theorem aux_le_lem_74 {k₀ k k' : A} (c0 : aux_sym_10149 k₀) (aux_sym_3549 : aux_sym_10149 k) (h_step_25497 : aux_sym_10149 k')
    (h1 : aux_sym_6 (C.z ^ 8 - k * T ^ 8 - k') ≤ aux_sym_326 (7 / 4)) (h2 : aux_sym_6 (C.p - k₀ * C.x * C.z) ≤ aux_sym_326 (3 / 2)) :
    (∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ aux_sym_6 (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ aux_sym_326 (13 / 4)) ∧
    ∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ aux_sym_6 (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ aux_sym_326 (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.aux_exists_lem_85 c0 aux_sym_3549 h_step_25497
  obtain ⟨u, u', f, f', e'⟩ := C.aux_exists_lem_568 c0 aux_sym_3549 h_step_25497
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.aux_decl_302 k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.aux_decl_302 k₀ k k' h1 h2⟩
end aux_sym_190

end aux_sym_5167.AuxNs1900

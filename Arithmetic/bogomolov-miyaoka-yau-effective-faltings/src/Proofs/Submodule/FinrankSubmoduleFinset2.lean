import Proofs.NumberField.NumberFieldPlaceMatrix18
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.Submodule.FinrankSubmoduleNnreal3
import Proofs.Submodule.SubmoduleNnrealFinset8
import Proofs.Derivation.DerivationNnrealFinsetEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291

namespace AuxNs215

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def aux_sym_311 (V : Submodule k F) (D : AuxNs84 k F) : Prop :=
  V ≤ aux_sym_2217 k D ∧ ∀ P : aux_sym_9762 k F, ∃ s ∈ V, s ≠ 0 ∧ P.aux_sym_61 s + D P = 0

theorem finsupp_le_lem_13 (A : AuxNs84 k F) (P : aux_sym_9762 k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [AuxNs699 k F]

theorem finsupp_eq_lem_102 (A : AuxNs84 k F) (P : aux_sym_9762 k F) : AuxNs84.aux_sym_377 (A - Finsupp.single P 1) = A.aux_sym_377 - 1 := by
  rw [AuxNs84.aux_lem_22815]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem aux_lem_31732 {A B : AuxNs84 k F} (h : A ≤ B) : A.aux_sym_377 ≤ B.aux_sym_377 := by
  have : 0 ≤ AuxNs84.aux_sym_377 (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [AuxNs84.aux_lem_22815] at this
  omega

variable (cl : AuxNs2638)
include cl

theorem aux_le_lem_931 {A : AuxNs84 k F} (h : aux_sym_2217 k A ≠ ⊥) : 0 ≤ A.aux_sym_377 :=
  not_lt.mp fun h' => h (cl.fld_544 k F A h')

theorem finsupp_iff_lem_10 {A : AuxNs84 k F} {P : aux_sym_9762 k F} {s : F} (h : s ∈ aux_sym_2217 k A) :
    s ∉ aux_sym_2217 k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.aux_sym_61 s + A P = 0 := by
  classical
  rw [cl.aux_sym_3971] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.aux_iff_lem_967 s0).mp (h Q)
    rw [Q.aux_iff_lem_967 s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.aux_iff_lem_967 s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem le_of_submodule_lem_26 {V : Submodule k F} (hV : V ≠ ⊥) {A : AuxNs84 k F} (h : V ≤ aux_sym_2217 k A) : ∃ D ≤ A, aux_sym_311 V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.aux_sym_377 < n := ⟨A.aux_sym_377.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (aux_le_lem_931 cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ aux_sym_2217 k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [finsupp_eq_lem_102]; omega)
      exact ⟨D, h1.trans (finsupp_le_lem_13 A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (finsupp_iff_lem_10 cl (h s1)).mp s2⟩

theorem finrank_le_lem_3 {A B : AuxNs84 k F} (h : A ≤ B) : finrank k (aux_sym_2217 k A) ≤ finrank k (aux_sym_2217 k B) :=
  have := cl.fld_1753 k F B
  Submodule.finrank_mono (aux_le_lem_9854 cl.aux_sym_3971 h)

theorem finrank_iff_lem {A : AuxNs84 k F} : aux_sym_2217 k A ≠ ⊥ ↔ 0 < finrank k (aux_sym_2217 k A) := by
  have := cl.fld_1753 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem finrank_finsupp_iff_lem {A : AuxNs84 k F} {P : aux_sym_9762 k F} : finrank k (aux_sym_2217 k (A - Finsupp.single P 1)) < finrank k (aux_sym_2217 k A) ↔
    ∃ s ∈ aux_sym_2217 k A, s ≠ 0 ∧ P.aux_sym_61 s + A P = 0 := by
  have := cl.fld_1753 k F A
  have := cl.fld_1753 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (finsupp_iff_lem_10 cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (aux_le_lem_9854 cl.aux_sym_3971 (finsupp_le_lem_13 A P)) fun e => (finsupp_iff_lem_10 cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem aux_mem_lem_20 {A B : AuxNs84 k F} {s t : F} (hs : s ∈ aux_sym_2217 k A) (ht : t ∈ aux_sym_2217 k B) : s * t ∈ aux_sym_2217 k (A + B) :=
  ((AuxNs417.aux_lem_10911 cl k F X).2 A).2.1 B s hs t ht

theorem finrank_finsupp_le_lem_4 (A : AuxNs84 k F) (P : aux_sym_9762 k F) :
    finrank k (aux_sym_2217 k A) ≤ finrank k (aux_sym_2217 k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.aux_sym_3234 k F X A
  have h2 := cl.aux_sym_3234 k F X (A - Finsupp.single P 1)
  have h3 := finrank_le_lem_3 cl (sub_le_sub_left (finsupp_le_lem_13 A P) X.K)
  rw [finsupp_eq_lem_102] at h2
  omega

theorem aux_lem_20864 {A B : AuxNs84 k F} (hA : 0 < finrank k (aux_sym_2217 k A)) (hB : 0 < finrank k (aux_sym_2217 k B)) :
    finrank k (aux_sym_2217 k A) + finrank k (aux_sym_2217 k B) ≤ finrank k (aux_sym_2217 k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.aux_sym_377 + B.aux_sym_377 < n := ⟨(A.aux_sym_377 + B.aux_sym_377).toNat + 1, by omega⟩
  have := cl.fld_2430 k F
  obtain ⟨P⟩ : Nonempty (aux_sym_9762 k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := aux_le_lem_931 cl ((finrank_iff_lem cl).mpr hA)
    have := aux_le_lem_931 cl ((finrank_iff_lem cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [finsupp_eq_lem_102]; omega)
    have aux_sym_8407 := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [finsupp_eq_lem_102]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at aux_sym_8407
    have a2 := finrank_finsupp_le_lem_4 cl X A P
    have aux_sym_6691 := finrank_finsupp_le_lem_4 cl X B P
    have c1 := finrank_le_lem_3 cl (finsupp_le_lem_13 (A + B) P)
    by_cases a3 : finrank k (aux_sym_2217 k (A - Finsupp.single P 1)) < finrank k (aux_sym_2217 k A)
    · by_cases aux_sym_5404 : finrank k (aux_sym_2217 k (B - Finsupp.single P 1)) < finrank k (aux_sym_2217 k B)
      · obtain ⟨s, s1, s2, aux_sym_7098⟩ := (finrank_finsupp_iff_lem cl).mp a3
        obtain ⟨t, t1, t2, aux_sym_9222⟩ := (finrank_finsupp_iff_lem cl).mp aux_sym_5404
        have c2 := (finrank_finsupp_iff_lem cl (A := A + B) (P := P)).mpr ⟨s * t, aux_mem_lem_20 cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.aux_sym_7194 k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem aux_lem_523 {A : AuxNs84 k F} (h : 0 ≤ A) : 0 < finrank k (aux_sym_2217 k A) :=
  (finrank_iff_lem cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, aux_le_lem_9854 cl.aux_sym_3971 h (alg_hom_mem_lem_73 cl.aux_sym_3971 cl.fld_124 1), by simp⟩)

theorem finrank_eq_lem_87 : finrank k (aux_sym_2217 k X.K) = aux_sym_2928 k F := by
  have h1 := cl.aux_sym_3234 k F X X.K
  have h2 := cl.fld_1456 k F 0 le_rfl
  have h3 := aux_lem_523 cl (A := (0 : AuxNs84 k F)) le_rfl
  have h4 := cl.fld_1093 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem finrank_le_of_submodule_lem_9 {V : Submodule k F} (hV : V ≠ ⊥) {D : AuxNs84 k F} (h : V ≤ aux_sym_2217 k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.aux_sym_377 := by
  have := cl.fld_1753 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := aux_lem_20864 cl X ((finrank_iff_lem cl).mp (ne_bot_of_le_ne_bot hV h)) (aux_lem_523 cl (sub_nonneg.mpr hD))
  have h2 := cl.aux_sym_3234 k F X D
  rw [add_sub_cancel, finrank_eq_lem_87 cl X] at h1
  omega

theorem aux_sym_311.mul {V : Submodule k F} {D B : AuxNs84 k F} (h : aux_sym_311 V D)
    (hB : 2 * (aux_sym_2928 k F : ℤ) - 2 < B.aux_sym_377 - D.aux_sym_377) : V * aux_sym_2217 k B = aux_sym_2217 k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => aux_mem_lem_20 cl X (h.1 hs) ht)
    (AuxNs417.aux_lem_14087 cl (AuxNs417.aux_lem_10911 cl) k F X D B V h.1 h.2 (by rwa [AuxNs84.aux_lem_22815]))

theorem aux_mem_lem_1230 {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.aux_sym_3971] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.fld_1474 k F P
  obtain ⟨z0, aux_sym_7014⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.aux_decl_218 (-((7 : ℤ) • X.K + 0) P) c → P.aux_decl_218 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.aux_lem_27824 ?_ (P.aux_sym_1014 cl.aux_sym_7194 hc (.inr le_rfl))
    rw [P.aux_lem_108 cl.aux_sym_7194 (inv_ne_zero z0), P.aux_eq_lem_15486 cl.aux_sym_7194 z0]
    simp [aux_sym_7014]
  have d : ∀ c : F, P.aux_decl_218 0 c → P.aux_decl_218 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((AuxNs417.aux_lem_27421 cl k F X P z hz).2 c hc).1 1
  have w := P.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 (P.aux_sym_1014 cl.aux_sym_7194 (r a (h P)) (d _ (r a' (h' P))))
    (P.aux_sym_1014 cl.aux_sym_7194 (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.aux_sym_1014 cl.aux_sym_7194 w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.aux_lem_108 cl.aux_sym_7194 z0] at w'
  refine P.aux_lem_27824 ?_ w'
  simp [aux_sym_7014]

theorem aux_eq_lem_6957 (hg : 2 ≤ aux_sym_2928 k F) :
    aux_sym_311 (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact aux_mem_lem_1230 cl X h h'
  have h_step_52562 : AuxNs84.aux_sym_377 ((7 : ℤ) • X.K + 0) = 7 * (2 * aux_sym_2928 k F - 2) := by
    rw [add_zero, AuxNs84.aux_lem_9692, cl.fld_1093]
  obtain ⟨a, h, a0, a1⟩ := ((AuxNs417.aux_lem_10911 cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', aux_sym_3389, aux_sym_8407⟩ := ((AuxNs417.aux_lem_10911 cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [finsupp_eq_lem_102]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at aux_sym_8407
  obtain ⟨z0, aux_sym_7014⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P (z := a' / a)
    (by rw [P.aux_eq_lem_10546 cl.aux_sym_7194 aux_sym_3389 a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', aux_le_lem_9854 cl.aux_sym_3971 (finsupp_le_lem_13 _ P) h', rfl⟩, ?_⟩
  rw [e, cl.aux_sym_7194 k F P _ _ (pow_ne_zero 2 a0) z0, P.aux_lem_108 cl.aux_sym_7194 a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end AuxNs215

theorem aux_sym_7010 (cl : AuxNs2638) : AuxNs1902 := by
  intro k K _ _ _ _ X hg
  have h := (AuxNs215.aux_eq_lem_6957 cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, AuxNs84.aux_lem_9692, cl.fld_1093 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (aux_sym_2217 k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end aux_sym_5167.AuxNs6225.AuxNs1402

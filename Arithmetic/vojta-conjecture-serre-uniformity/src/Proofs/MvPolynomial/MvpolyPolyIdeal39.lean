import Proofs.Derivation.DerivationMvpolyPolyLe3

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial
open D (aux_sym_1455 mvpolyAlgHomDef_11 aux_sym_7418 aux_sym_7609 aux_decl_179)

namespace AuxNs5737

section
variable {K : Type} [Field K]

theorem aux_lem_23750 (a : ℕ) (h : K[X]) : aux_sym_7418 a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem aux_lem_27786 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (k : ℕ) : aux_sym_7418 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using aux_lem_23750 a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.aux_lem_28977 K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem aux_lem_1881 (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (p * (auxDef_11965 a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : aux_sym_1455 K) ^ k).IsWeightedHomogeneous
      (aux_sym_5807 (auxDef_11965 a N) p) (k * aux_sym_5807 (auxDef_11965 a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : aux_sym_1455 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) m →
      φ.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* aux_sym_1455 K) n, ← pow_one (MvPolynomial.X (v, 1) : aux_sym_1455 K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : aux_sym_1455 K)]
  exact (wt (by simp [aux_sym_5807, auxDef_11965]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [aux_sym_5807, auxDef_11965]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem of_poly_lem_160 {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : aux_sym_7418 a (a * N) G)
    (hu : aux_sym_7418 a n u) (hh : u = G * h) : aux_sym_7418 a (n - a * N) h := by
  have := ((D.aux_lem_28977 K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end AuxNs5737

open AuxNs5737 in
set_option maxHeartbeats 1000000 in
theorem aux_lem_29255 : AuxNs5737 := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs aux_sym_626 ρ R R' h_step_50624 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := h_step_50624
  have aux_sym_4153 := hA.a1
  have hmonic := hA.monic
  have aux_sym_8921 := hA.deg
  have hwG := hA.aux_sym_3521
  have hwc := hA.aux_sym_1733
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := aux_sym_5336 p (n + 2) with hk
  set o := aux_sym_165 p (n + 2) with ho
  have h_step_12366 : D.aux_sym_6867 p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have h_step_10580 : aux_sym_6867 p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [aux_sym_6867]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have aux_sym_10106 := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have h_step_21241 : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [h_step_21241] at h5 aux_sym_10106 ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = aux_sym_6612 at h5 aux_sym_10106
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set h_step_39043 := aux_sym_6867 p a (n + 2) with h_step_44307
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * h_step_39043 with hM
  have aux_sym_1201 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * h_step_39043 := by rw [h_step_10580]; ring_nf; omega
  have h_step_36352 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * h_step_39043 := by rw [h_step_10580]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have h_step_51747 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, h_step_10580]; ring_nf at hh ⊢; omega
  have h_step_8043 : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, h_step_10580]; ring_nf at hh ⊢; omega
  have h_step_45592 : p + p * E ≤ M := by rw [hM, hE, h_step_10580]; ring_nf; omega
  have aux_sym_4976 : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have aux_sym_9430 : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have h_step_48051 : (1 : ℤ) ≤ a := by exact_mod_cast aux_sym_4153
  have hnz : (0 : ℤ) ≤ n := by positivity
  have h_step_1962 : (0 : ℤ) ≤ δ := by positivity
  have h_step_49685 : (0 : ℤ) ≤ k := by positivity
  have h_step_43680 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have h_step_19024 : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have h_step_1694 : ((D.aux_sym_6867 p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [h_step_12366]; push_cast; ring
  have h_step_6021 : ((h_step_39043 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [h_step_10580]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have h_step_44327 : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have aux_sym_1112 : (0 : ℤ) ≤ p * a := by positivity
  have aux_sym_3185 : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have h_step_8000 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, aux_sym_1264, hmono, hdt, aux_sym_2511, -, -, -⟩ := D.aux_lem_28977 K a
  have h_step_49276 : aux_sym_7418 a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := aux_lem_23750 a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : aux_sym_7418 a (a * (n + 2 : ℕ) - a) (derivative G) := aux_sym_2511 _ _ hwG
  have hgt : aux_sym_7418 a (a * (n + 2 : ℕ) - 1) (aux_decl_179 G) := hdt _ _ hwG
  obtain ⟨k1', aux_sym_6640⟩ := h1
  obtain ⟨aux_sym_1630, aux_sym_969⟩ := h2
  obtain ⟨h_step_43483, aux_sym_9068⟩ := h3
  have aux_sym_3055 : aux_sym_7418 a (((p * δ : ℕ) : ℤ) + h_step_39043 - a * (n + 2 : ℕ)) k1' := by
    refine of_poly_lem_160 hmonic aux_sym_8921 hwG (aux_sym_1264 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_step_49276 hq))
      (aux_sym_1264 _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 aux_sym_6640
    · rw [h_step_1694, h_step_6021]; push_cast; linarith
    · rw [h_step_6021]; push_cast; linarith
    · rw [h_step_6021]; push_cast; linarith
  have aux_sym_2416 : aux_sym_7418 a (((p * δ : ℕ) : ℤ) + h_step_39043 - (a + 1) * p - a * (n + 2 : ℕ)) aux_sym_1630 := by
    refine of_poly_lem_160 hmonic aux_sym_8921 hwG (aux_sym_1264 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_step_49276 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (aux_lem_27786 hg p) hρ))).2 aux_sym_969
    · rw [h_step_1694, h_step_6021]; push_cast; linarith
    · rw [h_step_6021]; push_cast; linarith
  have aux_sym_9490 : aux_sym_7418 a (((p * δ : ℕ) : ℤ) + h_step_39043 - 2 * p - a * (n + 2 : ℕ)) h_step_43483 := by
    refine of_poly_lem_160 hmonic aux_sym_8921 hwG (aux_sym_1264 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_step_49276 hqt))
      (aux_sym_1264 _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (aux_lem_27786 hgt p) hρ))).1).2 aux_sym_9068
    · rw [h_step_1694, h_step_6021]; push_cast; linarith
    · rw [h_step_6021]; push_cast; linarith
    · rw [h_step_6021]; push_cast; linarith
  have h_step_55091 : D.aux_sym_6867 p a (n + 2) ≤ h_step_39043 := by rw [h_step_12366, h_step_10580]; ring_nf; omega
  have h_step_1306 : (2 : ℤ) * (n + 2) * (D.aux_sym_6867 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (h_step_39043 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) h_step_55091
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (aux_sym_1455 K) (aux_sym_907 K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with h_step_33335
  have hW : W ≠ 0 := mvpoly_alg_hom_ne_zero_lem_17 (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, h_step_8569⟩ : ∃ χ : K[X][X] →+* aux_sym_907 K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, aux_sym_7418 a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [h_step_8569]
    exact mvpoly_eq_of_poly_ring_hom_lem_3 ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (mvpolyPolyAevalDef_20 C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ aux_sym_6640
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ aux_sym_1630 := by
    have := congrArg χ aux_sym_969
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have aux_sym_1252 : χ (C Δ) ^ p * χ aux_sym_626 - (χ R' + χ (aux_decl_179 G) ^ p * χ ρ) = χ G * χ h_step_43483 := by
    have := congrArg χ aux_sym_9068
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have h_step_30850 : ι (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a (n + 2) G)) = W ^ E * χ G := by
    rw [eq_of_poly_lem_67]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with h_step_54389
  set h_step_43083 := lead (K := K) p (2 * (n + 2)) 0 with h_step_29646
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι h_step_43083 / W ^ (p * (2 * (n + 2) + 1)) with aux_sym_9572
  set aux_sym_9435 := ι (aux_sym_4170 p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have h_step_14389 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have h_step_51640 : ι h_step_43083 = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [aux_sym_9572]; field_simp
  have h_step_18658 : ι (aux_sym_4170 p a (n + 2) G C0) = W ^ (p * E) * aux_sym_9435 := by rw [hV1]; field_simp
  have aux_sym_5830 : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have h_step_50981 : MvPolynomial.X (2, 0) ^ p * aux_sym_4170 p a (n + 2) G C0 - (E : aux_sym_1455 K) * MvPolynomial.X (2, 1) *
      mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * mvpolyAlgHomDef_11 K C0 +
        mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyPolySumDef_9 a (n + 2) G)) ^ p * L1 +
        mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 0 (mvpolyPolySumDef_9 a (n + 2) G)) ^ p * h_step_43083 :=
    mvpoly_lem_131 C0 (of_poly_lem_129 (by exact_mod_cast hwG))
  have aux_sym_9176 : mvpolyAlgHomDef_11 K C0 = hom a (n + 2) (p * E) (mvpolyPolyAevalDef_20 C0) :=
    eq_of_mvpoly_lem_241 hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [aux_sym_9176, mvpoly_eq_of_poly_lem_2, mvpoly_eq_of_poly_lem_3] at h_step_50981
  have h_step_50068 := congrArg ι h_step_50981
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at h_step_50068
  have h_step_13307 : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := aux_sym_4976
  have h_step_38935 : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := aux_sym_9430
  rw [h_step_30850, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub h_step_13307]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub h_step_38935]; ring)),
    h_step_14389, h_step_51640, h_step_18658, aux_sym_5830] at h_step_50068
  have h_step_38466 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' h_step_13307).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_step_15516 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' h_step_38935).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_step_1974 : aux_sym_9435 - (E : aux_sym_907 K) * v1 * χ G ^ p =
      χ (mvpolyPolyAevalDef_20 C0) + χ (derivative G) ^ p * S1 + χ (aux_decl_179 G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination h_step_50068 + χ (derivative G) ^ p * S1 * h_step_38466 + χ (aux_decl_179 G) ^ p * T1 * h_step_15516
  have h_step_23364 : E ≤ M := by omega
  have h_step_38005 : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have h_step_23967 : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have h_step_5456 : p * (2 * (n + 2) + 1) ≤ M := by omega
  have h_step_30354 : p * E ≤ M := by omega
  have h_step_51302 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * aux_sym_6867 p a (n + 2) := aux_sym_1201
  have h_step_19021 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * aux_sym_6867 p a (n + 2) := h_step_36352
  have h_step_1702 : (2 : ℤ) * (n + 2) * (D.aux_sym_6867 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((aux_sym_6867 p a (n + 2) : ℕ) : ℤ) := h_step_1306
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have h_step_18151 : (0 : ℤ) ≤ (h_step_39043 : ℕ) := by positivity
  have h_step_35118 : (0 : ℤ) ≤ n * (h_step_39043 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have aux_sym_8218 : 2 * ((n + 2 : ℕ) : ℤ) * (D.aux_sym_6867 p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * aux_sym_6867 p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have h_step_2386 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.aux_sym_6867 p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * aux_sym_6867 p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_51302]; linarith
  have h_step_51176 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.aux_sym_6867 p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * aux_sym_6867 p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_19021]; linarith
  have aux_sym_2847 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have h_step_6174 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_5456]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_39043 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_23364]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_39043 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_23364, Nat.cast_sub h_step_38005]; rw [hM, hE]; push_cast; linarith
  have aux_sym_10146 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_39043 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_23364, Nat.cast_sub h_step_23967]; rw [hM, hE]; push_cast; linarith
  have h_step_54197 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_30354]; rw [hM, hE, h_step_10580]; push_cast; linarith
  have h_step_53874 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub h_step_45592]; rw [hM, hE, h_step_10580]; push_cast; linarith
  set aux_sym_5737 := mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a (n + 2) G) with h_step_16005
  set h_step_32920 := aux_sym_4170 p a (n + 2) G C0 with h_step_29040
  have h_step_53533 : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * aux_sym_3382 p a (n + 2) q qs aux_sym_626) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ aux_sym_626 * T1)) := by
    simp only [aux_sym_3382, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (aux_lem_23750 a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * aux_sym_6867 p a (n + 2)) hq aux_sym_8218,
      hχ (e := 2 * (n + 2) * aux_sym_6867 p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs h_step_2386,
      hχ (e := 2 * (n + 2) * aux_sym_6867 p a (n + 2) - p * (2 * (n + 2) + 1)) hqt h_step_51176, h_step_14389, h_step_51640]
    have aux_sym_6060 : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * aux_sym_6867 p a (n + 2)) = W ^ M := by
      rw [hM, h_step_44307, ← pow_mul, ← pow_add]; ring_nf
    have aux_sym_8277 := pow_sub_mul_pow W h_step_51302
    have aux_sym_8806 := pow_sub_mul_pow W h_step_19021
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ aux_sym_626 * T1) * aux_sym_6060 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * aux_sym_8277 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ aux_sym_626 * T1 * aux_sym_8806
  have aux_sym_7674 : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR aux_sym_2847
  have h_step_36348 : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_step_43083) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' h_step_6174, h_step_51640]
    linear_combination χ R' * T1 * pow_sub_mul_pow W h_step_5456
  have t1 : ι (aux_sym_5737 * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, h_step_30850, hχ aux_sym_3055 c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W h_step_23364
  have t2 : ι (aux_sym_5737 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) aux_sym_1630 * L1) =
      W ^ M * (χ G * χ aux_sym_1630 * S1) := by
    rw [map_mul, map_mul, h_step_30850, hχ aux_sym_2416 c2, h_step_14389]
    linear_combination χ G * χ aux_sym_1630 * S1 * (W ^ E * pow_sub_mul_pow W h_step_38005 + pow_sub_mul_pow W h_step_23364)
  have aux_sym_9222 : ι (aux_sym_5737 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_step_43483 * h_step_43083) =
      W ^ M * (χ G * χ h_step_43483 * T1) := by
    rw [map_mul, map_mul, h_step_30850, hχ aux_sym_9490 aux_sym_10146, h_step_51640]
    linear_combination χ G * χ h_step_43483 * T1 * (W ^ E * pow_sub_mul_pow W h_step_23967 + pow_sub_mul_pow W h_step_23364)
  have h_step_5653 : ι (h_step_32920 * hom a (n + 2) (M - p * E) ρ) = W ^ M * (aux_sym_9435 * χ ρ) := by
    rw [map_mul, h_step_18658, hχ hρ h_step_54197]
    linear_combination aux_sym_9435 * χ ρ * pow_sub_mul_pow W h_step_30354
  have h_step_7214 : ι (aux_sym_5737 ^ p * ((E : aux_sym_1455 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : aux_sym_907 K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, h_step_30850, map_mul, map_mul, map_natCast, aux_sym_5830, hχ hρ h_step_53874]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W h_step_45592
    linear_combination χ G ^ p * (E : aux_sym_907 K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * aux_sym_3382 p a (n + 2) q qs aux_sym_626 =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_step_43083 +
        aux_sym_5737 * hom a (n + 2) (M - E) k1' + aux_sym_5737 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) aux_sym_1630 * L1 +
        aux_sym_5737 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_step_43483 * h_step_43083 + h_step_32920 * hom a (n + 2) (M - p * E) ρ -
        aux_sym_5737 ^ p * ((E : aux_sym_1455 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply alg_hom_injective_lem_5
    rw [h_step_53533]
    simp only [map_add, map_sub]
    rw [aux_sym_7674, h_step_36348, t1, t2, aux_sym_9222, h_step_5653, h_step_7214]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * aux_sym_1252 - χ ρ * h_step_1974)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : aux_sym_1455 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := of_poly_lem_60 (K := K) p hq aux_sym_8218
    have e2 := (of_poly_lem_60 (K := K) p hqs h_step_2386).mul
      (aux_lem_1881 (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have aux_sym_7858 := (of_poly_lem_60 (K := K) p hqt h_step_51176).mul
      (aux_lem_1881 (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold aux_sym_3382
    exact (e1.add (wt (by simp [auxDef_11965]; omega) e2)).add (wt (by simp [auxDef_11965]; omega) aux_sym_7858)
  ·
    have aux_sym_2682 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * aux_sym_6867 p a (n + 2) + 2 * (n + 2) * aux_sym_5336 p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, h_step_44307, hk]; push_cast; linarith
    have h_step_55361 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * aux_sym_6867 p a (n + 2) + 2 * (n + 2) * aux_sym_5336 p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h_step_5456]; rw [hM, h_step_44307, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := mvpoly_of_poly_lem (K := K) hR aux_sym_2682
    obtain ⟨B, hB⟩ := mvpoly_of_poly_lem (K := K) hR' h_step_55361
    have m0 : (MvPolynomial.X (2, 0) : aux_sym_1455 K) ^ (2 * (n + 2) * aux_sym_6867 p a (n + 2) + 2 * (n + 2) * aux_sym_5336 p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * aux_sym_6867 p a (n + 2) + 2 * (n + 2) * aux_sym_5336 p (n + 2)), aux_sym_5737, h_step_32920} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h_step_21312 : aux_sym_5737 ∈ Ideal.span {(MvPolynomial.X (2, 0) : aux_sym_1455 K) ^ (2 * (n + 2) * aux_sym_6867 p a (n + 2) +
        2 * (n + 2) * aux_sym_5336 p (n + 2)), aux_sym_5737, h_step_32920} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_step_41198 : h_step_32920 ∈ Ideal.span {(MvPolynomial.X (2, 0) : aux_sym_1455 K) ^ (2 * (n + 2) * aux_sym_6867 p a (n + 2) +
        2 * (n + 2) * aux_sym_5336 p (n + 2)), aux_sym_5737, h_step_32920} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_21312))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_step_21312))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_step_21312)))
      (Ideal.mul_mem_right _ _ h_step_41198)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_21312 p (by omega)))
  ·
    intro ξ h0 h_step_48525 hw aux_sym_8036 hQ
    apply aux_sym_8036
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [h_step_29646] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, h_step_48525, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [mvpoly_eval_lem_20 hR aux_sym_2847 ξ hw, mvpoly_eval_lem_20 hR' h_step_6174 ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) h_step_5456
    have aux_sym_10106 : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * aux_sym_7609 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + aux_sym_7609 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination aux_sym_7609 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination aux_sym_10106

end aux_sym_5167.AuxNs4750

module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal27

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3541

theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_eq_of_mvpoly_lem_232 {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem ideal_aeval_eq_lem {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_mvpoly_ideal_lem_2 {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem of_mvpoly_lem_273 {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : AuxNs3541 ρ)

theorem aux_lem_24941 (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact of_mvpoly_lem_273 ((isHomogeneous_X k (F.aux_sym_7565 d)).mul (F.fld_129 d))
    (by have := F.pos; omega)

theorem mvpoly_lem_239 (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact of_mvpoly_lem_273 ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def aux_sym_378 (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.mvpoly_ideal_mem_lem_5 1 (F.mvpoly_lem_239 b l)).choose

theorem aux_lem_8277 (b l : Fin (r + 1)) : (F.aux_sym_378 b l).IsHomogeneous 1 :=
  (F.mvpoly_ideal_mem_lem_5 1 (F.mvpoly_lem_239 b l)).choose_spec.1

theorem ideal_aeval_mem_lem (b l : Fin (r + 1)) :
    aeval F.Φ (F.aux_sym_378 b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.mvpoly_ideal_mem_lem_5 1 (F.mvpoly_lem_239 b l)).choose_spec.2

def aux_sym_257 (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.mvpoly_ideal_mem_lem_5 (F.D - 1) ((F.fld_129 c).pow F.D)).choose

theorem aux_lem_7670 (c : Fin (F.r₁ + 1)) : (F.aux_sym_257 c).IsHomogeneous (F.D - 1) :=
  (F.mvpoly_ideal_mem_lem_5 (F.D - 1) ((F.fld_129 c).pow F.D)).choose_spec.1

theorem ideal_aeval_mem_lem_2 (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.aux_sym_257 c) - F.aux_sym_9082 c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.mvpoly_ideal_mem_lem_5 (F.D - 1) ((F.fld_129 c).pow F.D)).choose_spec.2

def aux_sym_271 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.aux_sym_378 (F.aux_sym_7565 c) l * F.aux_sym_257 c

theorem aux_lem_24633 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.aux_sym_271 c l).IsHomogeneous F.D := by
  exact of_mvpoly_lem_273 ((F.aux_lem_8277 (F.aux_sym_7565 c) l).mul (F.aux_lem_7670 c))
    (by have := F.pos; omega)

theorem ideal_aeval_lem (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.aux_sym_271 c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.aux_sym_7565 c) ^ (F.D - 1) * F.aux_sym_9082 c ^ F.D)) := by
  rw [aux_sym_271, map_mul, map_mul, Ideal.Quotient.eq.2 (F.ideal_aeval_mem_lem _ l), Ideal.Quotient.eq.2 (F.ideal_aeval_mem_lem_2 c),
    ← map_mul, mul_assoc]

theorem ideal_aeval_mem_lem_4 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.aux_sym_271 c l) - X l * (X (F.aux_sym_7565 c) ^ (F.D - 1) * F.aux_sym_9082 c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.ideal_aeval_lem c l)

abbrev auxDef_7584 : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def aux_sym_282 : F.auxDef_7584 → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.aux_sym_378 (F.aux_sym_7565 c) (F.aux_sym_7565 c) * F.aux_sym_257 c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.aux_sym_271 c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.aux_sym_378 (F.aux_sym_7565 c) (F.aux_sym_7565 c) * aeval (F.aux_sym_271 c) (F.Φ d)

def cardDef_20 : ℕ := Fintype.card F.auxDef_7584

def aux_sym_359 (i : Fin F.cardDef_20) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.aux_sym_282 ((Fintype.equivFin F.auxDef_7584).symm i)

theorem aux_exists_lem_530 (hρ : AuxNs70 ρ) (i : F.auxDef_7584) : ∃ e, (F.aux_sym_282 i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.aux_sym_378 (F.aux_sym_7565 c) (F.aux_sym_7565 c) * F.aux_sym_257 c).IsHomogeneous F.D := by
      convert (F.aux_lem_8277 _ _).mul (F.aux_lem_7670 c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.aux_lem_24633 c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.aux_lem_8277 _ _).mul ((F.aux_lem_24941 d).aeval _ (F.aux_lem_24633 c)))⟩

theorem aux_lem_21767 (hρ : AuxNs70 ρ) : AuxNs70 F.aux_sym_359 :=
  fun i => F.aux_exists_lem_530 hρ _

theorem ideal_aeval_mem_lem_3 (hρ : AuxNs70 ρ) (i : F.auxDef_7584) :
    aeval F.Φ (F.aux_sym_282 i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.aux_sym_378 b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.ideal_aeval_mem_lem b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.aux_sym_7565 d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.aux_sym_9082 d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.aux_sym_271 c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.aux_sym_7565 c) ^ (F.D - 1) * F.aux_sym_9082 c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [aeval_eq_of_mvpoly_lem_232, ideal_aeval_eq_lem]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.aux_sym_271 c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.aux_sym_7565 c) ^ (F.D - 1) * F.aux_sym_9082 c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.ideal_aeval_lem, map_mul, mul_comm]
    rw [this, aeval_eq_of_mvpoly_lem_114 hp, ← ideal_aeval_eq_lem, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [aux_sym_282, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.ideal_aeval_mem_lem_2 c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [aux_sym_282]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [aux_sym_282, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.aux_lem_24941 d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def aux_sym_6738 (T : AuxNs3260 ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.aux_sym_3628 R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.aux_sym_6738 P (F.aux_sym_7565 c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem aeval_eq_zero_lem_29 (hρ : AuxNs70 ρ) {T : AuxNs3260 ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.aux_sym_3628 R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.aux_sym_6738 T P c z) (i : Fin F.cardDef_20) :
    aeval z (F.aux_sym_359 i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, h_step_55826⟩ := T.aux_sym_4737 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.aux_exists_lem_530 hρ ((Fintype.equivFin F.auxDef_7584).symm i)
  change aeval z (F.aux_sym_282 _) = 0
  rw [hz', aeval_eq_of_mvpoly_lem_114 he, ← aeval_eq_of_mvpoly_lem_232,
    aeval_eq_of_mvpoly_ideal_lem_2 h_step_55826 (q := 0) (by rw [sub_zero]; exact F.ideal_aeval_mem_lem_3 hρ _), map_zero, mul_zero]

theorem aux_sym_4273 {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.aux_sym_359 i) = 0) :
    ∃ P, F.aux_sym_6738 T P c z := by
  have hrel : ∀ i, aeval z (F.aux_sym_282 i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.auxDef_7584 i)
    change aeval z (F.aux_sym_282 ((Fintype.equivFin F.auxDef_7584).symm (Fintype.equivFin F.auxDef_7584 i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.aux_sym_271 c (F.aux_sym_7565 c)) = 1 := by
    have := hrel (.inl c)
    simp only [aux_sym_282, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [aux_sym_271, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.aux_sym_271 c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [aux_sym_282, aeval_eq_of_mvpoly_lem_232] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.aux_sym_271 c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.aux_sym_271 c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.aux_sym_4273 (hT (F.aux_sym_7565 c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.aux_sym_378 (F.aux_sym_7565 c) (F.aux_sym_7565 c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [aux_sym_282, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, aeval_eq_of_mvpoly_lem_232]

theorem aeval_eq_lem_124 {T : AuxNs3260 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.aux_sym_6738 P (F.aux_sym_7565 c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.aux_sym_271 c l) := by
  obtain ⟨hxb, h_step_55826⟩ := T.aux_sym_4737 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.aux_sym_9082 c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', aeval_eq_of_mvpoly_lem_114 (F.aux_lem_24633 c l), ← aeval_eq_of_mvpoly_lem_232,
    aeval_eq_of_mvpoly_ideal_lem_2 h_step_55826 (F.ideal_aeval_mem_lem_4 c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end AuxNs3541
end AuxNs3019.AuxNs3294

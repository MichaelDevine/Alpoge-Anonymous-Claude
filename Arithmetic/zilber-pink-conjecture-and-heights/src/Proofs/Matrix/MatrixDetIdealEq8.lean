import Proofs.Derivation.DerivationMvpolyMatrixIff5
import Proofs.Matrix.MatrixIdealRingHom9
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPowerSeries
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : AuxNs4060 n l} {μ ν : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {g u x : aux_sym_5046 n A}
theorem aux_eq_lem_3120 (r : IsRegular (p : A)) (h : aux_sym_10408 p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  aux_eq_lem_12856 (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem aux_eq_lem_1111 (r : IsRegular (p : A)) (h : aux_sym_10408 p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  aux_eq_lem_12856 (aux_sym_5810 r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem aux_lem_7830 (r : IsRegular (p : A)) (h : aux_sym_10408 p H Λ N x) (k : aux_sym_10408 p H Λ N (g * x)) : L.aux_sym_10576 H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine aux_eq_lem_12856 (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.aux_sym_8511, mul_smul_comm, smul_mul_assoc] using aux_eq_lem_3120 r h this
theorem conj (P : AuxNs4262 p A) (h : aux_sym_10408 p H ⊤ (2 * N) x) (a : AuxNs120 H.L u) (c : aux_sym_7783 p (4 * N + 1) u 1) : ∃ g, AuxNs120 H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := aux_eq_lem_1111 P.1 h
  choose v aux_sym_6589 using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext aux_sym_6589)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (aux_lem_11361 P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), aux_lem_7830 P.1 h (k ▸ aux_lem_9223 h (aux_lem_9638 (aux_decl_274 a)))⟩, k⟩
theorem aux_lem_23452 (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : aux_sym_10408 p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine aux_sym_5325 (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem aux_lem_935 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : aux_sym_10408 p H ⊤ (2 * N) (aux_sym_2809 p H μ N ν A) :=
  aux_lem_23452 (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem aux_lem_19411 (h : g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) ⊤) : AuxNs6441 H μ g :=
  (sup_le (c := (⟨⟨{g | AuxNs6441 H μ g}, aux_sym_3805⟩, aux_sym_10933.aux_lem_30365⟩ : Submonoid (aux_sym_5046 n A))) (fun _ t => (aux_eq_lem_5265 t).elim fun d e => e ▸ aux_lem_29681 d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : AuxNs6441 H μ (ad H.L A (Pi.single i 1)) := aux_iff_lem_1697.2 (aux_sym_8288.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [aux_sym_5566.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, aux_sym_3805 f f j k q, aux_sym_10933.aux_lem_30365 j k q, smul_zero, add_zero]))) h
end
def subringDef_43 : Prop := auxDef_3532 fun {p} e _ => (∀ g ∈ aux_sym_5566.G e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) (⊤ : Subring e.W), AuxNs120 e.H.L g) ∧
  (∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, ∃ g' ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, g * g' = 1) ∧ ∀ N, ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, aux_sym_10408 p e.H ⊤ (2 * N) x ∧ AuxNs6441 e.H e.μ x
theorem aux_lem_21615 (w : auxDef_6781) (rel : aux_sym_5566.auxDef_3761) : subringDef_43 := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (aux_lem_11361 (aux_sym_8840 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (aux_sym_5566.aux_sym_1389 ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨aux_lem_9223 (aux_lem_935 (aux_sym_8164 e.toAuxStruct242) q) (aux_lem_9638 (aux_decl_274 (r g m.1).1)), aux_sym_3805 (aux_lem_29681 _) (aux_lem_19411 m.1)⟩⟩

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {α β : aux_sym_5046 D.n ℚ} {d k M N : ℕ}
theorem aux_lem_10846 {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : auxDef_9580 p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, aux_sym_3308⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine of_norm_lem_18 (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ aux_sym_3308
  · exact aux_sym_3308.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (aux_sym_10707 _ _) (norm_nonneg _) (u _)
theorem aux_lem_2171 (c : d.Coprime p) (h : aux_sym_10430 D D (d * k) α) (u : aux_sym_4055 p α ∈ aux_sym_8795 D p M) : aux_sym_10430 D D k α := by
  have v := aux_iff_lem_890.1 u.2.2
  rw [aux_eq_lem_13502 h] at v
  obtain ⟨a, b, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_iff_lem_2089.1 h
  exact aux_iff_lem_2089.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, aux_sym_10118.1 fun i j => aux_lem_10846 c (aux_sym_10118.2 aux_sym_10146 i j) fun q => aux_lem_12701 u i j,
    aux_sym_10118.1 fun i j => aux_lem_10846 c (aux_sym_10118.2 aux_sym_10046 i j) fun q => v q i j⟩
theorem aux_sym_205 (D : AuxStruct54) (L j : ℕ) : ∃ κ : aux_sym_5046 D.n (ZMod L) → aux_sym_5046 D.n (aux_sym_1633 p), (∀ i, κ i ∈ aux_sym_8795 D p 3) ∧
    ∀ α, aux_sym_10430 D D (p ^ j) α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → ∃ i, normDef_41 L (aux_sym_4055 p α) (κ i) := by
  have : ∀ i : aux_sym_5046 D.n (ZMod L), ∃ κ ∈ aux_sym_8795 D p 3, ∀ α B, aux_sym_7836.aux_sym_3395 B = ((p ^ j : ℕ) : ℚ) • α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → B.map Int.cast = i →
      normDef_41 L (aux_sym_4055 p α) κ := fun i => by
    by_cases h : ∃ α B, aux_sym_7836.aux_sym_3395 B = ((p ^ j : ℕ) : ℚ) • α ∧ aux_sym_4055 p α ∈ aux_sym_8795 D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h
      refine ⟨_, aux_sym_6691, fun α B a1 _ a3 => of_prime_lem_86 aux_decl_168 ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (aux_sym_5404.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← aux_sym_8407]
      exact Matrix.ext fun r s => by simpa [aux_sym_7836.aux_sym_3395] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, aux_mem_lem_2615, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (aux_iff_lem_2089.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def ringHomDef_130 {L : ℕ} {a : aux_sym_9729 e L} (N : ℕ) (a' : aux_sym_9729 e L) (κ : aux_sym_5046 D.n (aux_sym_1633 p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : aux_sym_4702 e) : Prop :=
  ∃ α y, aux_decl_482 e N α y ∧ AuxNs2322 e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def aux_sym_10825 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {L _ U _} I => U.aux_sym_9049 → ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ aux_sym_8795 D p 3, U.aux_sym_10647 {z | ∃ x' g, AuxNs120 e.H.L g ∧ ringHomDef_130 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem aux_decl_137 (w : auxDef_6781) (aux_sym_7331 : subringDef_43) (aux_sym_638 : aux_sym_8605) (aux_sym_6690 : auxDef_3020) (aux_sym_8744 : auxDef_14198) : aux_sym_10825 := aux_lem_24481 (toE aux_sym_7331) <| aux_lem_24481 aux_sym_638 <| aux_lem_24481 aux_sym_6690 <| aux_lem_24481 aux_sym_8744 <|
    aux_decl_580 fun D C p _ e _ h3 _ aux_sym_8744 _ aux_sym_6690 _ ⟨E₀, aux_sym_638⟩ _ aux_sym_7331 N M c a m U φ I l nb aux_sym_3558 _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := aux_sym_7331.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, aux_sym_2616⟩ := e.fld_1150.fin M c
  obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := aux_sym_205 (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (aux_sym_6291 aux_sym_3558 (aux_sym_6690 _ E₀ aux_sym_638 M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × aux_sym_5046 D.n (ZMod (3 * M)) => {z | ∃ x' g, AuxNs120 e.H.L g ∧
    ringHomDef_130 N i.1.1 (κ i.2) (z.comp I.x) x' (g * (aux_sym_2809 p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, aux_sym_5336 i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, aux_sym_755, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := aux_sym_638
  obtain ⟨τ, s, hs, ⟨h, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩, v⟩ := f.ty2 N ν hν
  have k := aux_lem_5129 (aux_lem_5129 aux_sym_6212 (aux_lem_9974 f.del.1 f.del.2 N).1) (aux_lem_33225 hb)
  obtain ⟨d', β', h_step_32550, hb', aux_sym_5702⟩ := (aux_sym_8744.2.2.1 _ (aux_mem_lem_2260 k)).2
  rw [aux_eq_lem_13502 hb', ← aux_eq_lem_7517] at aux_sym_5702
  replace hb' := aux_lem_33225 hb'
  generalize β'⁻¹ = β' at hb' aux_sym_5702
  have aux_sym_2799 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, aux_eq_lem_14076 hb, mul_one]
  have ha : aux_sym_10430 D D (p ^ (2 * N)) _ := aux_lem_2171 (h_step_32550.mul_left cd) (by convert aux_lem_5129 hb' k using 1; ring) aux_sym_5702
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at aux_sym_2799 ha aux_sym_5702
  obtain ⟨a', m', aux_sym_444, E', u'⟩ := aux_sym_2616 _ (e.aux_sym_2926 _ _ _ ha (aux_lem_8419 u))
  obtain ⟨i, hi⟩ := aux_sym_5555 α ha aux_sym_5702
  obtain ⟨x, ε₀, -, e2, -, aux_sym_7858, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (aux_injective_lem_273 e.toLoc)) (eq_of_complex_lem_511 u (show aux_sym_4323 e ε₀ * E = aux_sym_4323 e ε * E by
    simpa only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one] using congrArg (fun x : AuxStruct153 e => x * aux_decl_38 β⁻¹) (aux_sym_7858.trans aux_sym_755.symm)))
  obtain ⟨x', ε', rfl, f2, -, aux_sym_9157, -⟩ := r M c a' (f1 m') β' aux_sym_444 E' ⟨d', h_step_32550, hb'⟩ (aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ u')
  have b := aux_lem_31527 (aux_decl_274 (aux_sym_7331.1 _ m₀.1)) (of_ring_hom_lem_48 (aux_decl_274 I.fr.1.1) z)
  obtain ⟨g, g2, aux_sym_8244⟩ := conj (aux_sym_8840 w _).2.1 (aux_lem_935 (aux_sym_8164 e.toAuxStruct242) hν) (aux_lem_31527 (aux_decl_274 e2) (aux_lem_28887 b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (det_lem_27 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact aux_sym_5200.aux_lem_5108 (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (aux_lem_31527 (aux_lem_28887 (aux_decl_274 f2)) (aux_lem_31527 (aux_decl_274 (aux_sym_7331.1 s (Submonoid.mem_sup_left hs.1))) (aux_decl_274 g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_step_32550, mul_one β ▸ aux_lem_5129 hb (aux_lem_3587 hb'.1), one_mul β' ▸ aux_lem_5129 (aux_lem_3587 hb.1) hb', rfl, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (aux_sym_2809 p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * aux_sym_2809 p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (det_lem_27 b), mul_assoc s, ← mul_assoc (aux_sym_2809 _ _ _ _ _ _), ← aux_sym_8244]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := aux_eq_lem_5265 ht
  obtain ⟨s, rfl⟩ := aux_eq_lem_5265 hs.1
  have cm : diagonal t * aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) = aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) * diagonal t := by
    rw [aux_sym_2809, diagonal_mul_diagonal, show aux_sym_4323 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : aux_sym_4323 e ε'⁻¹ * aux_sym_4323 e ε' = 1 := by
    rw [← aux_sym_561, nonsing_inv_mul _ (aux_sym_1904 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = aux_sym_4323 e _ * E
  rw [← mul_one α, ← aux_eq_lem_8832 hb, ← mul_assoc, aux_sym_2799, ← Matrix.one_mul E', ← i, aux_eq_lem_12289, aux_eq_lem_12289, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), aux_sym_9157, Matrix.mul_assoc _ (aux_sym_4323 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, aux_sym_561 _ F, ← Matrix.mul_assoc _ _ (aux_sym_4323 e F), cm, Matrix.mul_assoc _ _ (aux_sym_4323 e F), ← aux_sym_755, aux_sym_561 ε'⁻¹, aux_sym_561 _ ε₀]
  simp only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one]

end aux_sym_6671.aux_sym_6390.aux_sym_6650

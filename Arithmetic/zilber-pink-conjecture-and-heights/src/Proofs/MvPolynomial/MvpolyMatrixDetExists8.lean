import Proofs.MvPolynomial.MvpolyMatrixRingHom46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.A
open AuxStruct54 hiding mk
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : aux_sym_8950 p W m} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {g g' G G' : aux_sym_5046 n A}
theorem exists_of_ring_hom_lem_9 {ι : Type} [Fintype ι] (d : U.aux_sym_9049) {𝒪 : ι → Set (U.S →+* W)} (h : U.aux_sym_10647 {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.aux_sym_10647 (𝒪 i) := by
  by_contra! k
  simp only [aux_sym_8950.aux_sym_10647, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def aux_sym_152 (U : aux_sym_8950 p W m) {τ : Fin m → U.S} (h : AuxNs2954 p (eval₂Hom U.j τ)) : aux_sym_8950 p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem aux_lem_21163 (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : aux_decl_814 H μ (g * g') = aux_decl_814 H μ g * aux_decl_814 H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem aux_iff_lem_918 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : aux_sym_1456 p H μ ⊤ G) (f : AuxNs6441 H μ g) (u : IsUnit g.det) (f' : AuxNs6441 H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (aux_decl_814 H μ G) ↔ IsUnit (aux_decl_814 H μ G') := by
  have k : ∀ {g g' : aux_sym_5046 _ A}, AuxNs6441 H μ g' → aux_decl_814 H μ (g * g') = _ := fun f =>
    aux_lem_21163 fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : aux_sym_5046 _ A}, AuxNs6441 H μ g → IsUnit g.det → IsUnit (aux_decl_814 H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, aux_decl_814, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (aux_lem_21163 fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [aux_sym_2935, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : aux_sym_9729 e L} {b b' : aux_sym_9729 e L'} {c : aux_sym_9729 e L''}
  {α α' β β' : aux_sym_5046 D.n ℚ} {U : aux_sym_1547 e} {A : Type} [CommRing A] {y y' y'' : aux_sym_3583 D.n ℝ} {k k' : aux_sym_5046 D.n (aux_sym_1633 p)} {E E' : AuxStruct153 e}
  {ξ : a.R →+* e.w.V} {aux_sym_444 : a'.R →+* e.w.V} {Γ : aux_sym_5046 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem aux_lem_13614 {x : a.R →+* A} {x' x'' s t} (h : aux_sym_6424 a b x x' s) (k : aux_sym_6424 b c x' x'' t) : aux_sym_6424 a c x x'' (t * s) :=
  fun φ φ' d => aux_sym_6671.aux_sym_6522.aux_lem_4758 (h φ (.id _) d) (k _ φ' d)
theorem of_ring_hom_lem_42 {x : a.R →+* A} {x'} (h : aux_sym_6424 a b x x' (g.1.map x)) : aux_sym_6424 b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.eq_of_ring_hom_lem_79 (g := g) x) ▸ aux_lem_9328 (.of_mul_eq_one _ (X.eq_of_ring_hom_lem_160 x)) (h φ' φ d)
theorem hint (h : aux_sym_10430 D D (p ^ j) α) (q) : aux_sym_2031 q 1 (aux_sym_4055 p α) := (norm_lem_6 h).mono (by rw [Nat.cast_pow, norm_pow, aux_sym_10535 aux_decl_168, one_pow, inv_one])
variable (D j) in
theorem aux_sym_205 [NeZero L] : ∃ k : aux_sym_5046 D.n (ZMod L) → aux_sym_5046 D.n (aux_sym_1633 p), ∀ α, aux_sym_10430 D D (p ^ j) α → ∃ s, normDef_41 L (aux_sym_4055 p α) (k s) :=
  ⟨fun s => aux_sym_4055 p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, of_prime_lem_86 aux_decl_168 ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [aux_sym_7836.aux_sym_3395, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem aux_lem_10414 (c : d.Coprime p) (h : aux_sym_10430 D D d β) (h' : aux_sym_10430 D D d β') : aux_decl_482 e N α y → aux_decl_482 e N (β' * α * β⁻¹) (aux_sym_79 β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, h_step_47472⟩ => ⟨_, _, _, τ, w, c.mul_left r1, aux_lem_5129 h r2, aux_lem_5129 h' aux_sym_1252,
    by rw [aux_sym_8663, aux_lem_12298], aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, by rw [mul_assoc, ← mul_assoc β⁻¹, aux_eq_lem_14076 h, one_mul, mul_assoc, h_step_47472, mul_assoc]⟩
theorem aux_eq_lem_8833 (t : AuxNs2322 e N a a' k α y ξ aux_sym_444 Γ) (u : a.aux_sym_7508 ξ y' E) (u' : a'.aux_sym_7508 aux_sym_444 y'' E') :
    ∃ β, y'' = aux_sym_79 β y' ∧ AuxNs2322 e N a a' k β y' ξ aux_sym_444 Γ ∧ (aux_decl_482 e N α y → aux_decl_482 e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.aux_sym_7477 v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.aux_sym_7477 v').1 u'
  have s : aux_sym_79 (aux_sym_5088 γ') (aux_sym_79 α y) = aux_sym_79 (aux_sym_5088 γ' * α * (aux_sym_5088 γ)⁻¹) (aux_sym_79 (aux_sym_5088 γ) y) := by rw [aux_lem_12298, X.aux_eq_lem_1689 (aux_lem_11085 m), aux_lem_12298]
  refine ⟨_, s, ⟨by simpa using aux_lem_5129 (aux_lem_5129 (aux_lem_11085 m') h) (aux_lem_33225 (aux_lem_11085 m)), aux_lem_30736 ?_ cg, E, E', u, s ▸ u', ?_⟩,
    aux_lem_10414 (Nat.coprime_one_left p) (aux_lem_11085 m) (aux_lem_11085 m')⟩
  · have := aux_lem_707 (fun q => (hint (p := p) h q).aux_lem_3202 (aux_lem_24390 γ⁻¹)) (of_prime_lem_170 m' aux_decl_168)
    rw [one_mul] at this
    have := aux_lem_30736 this (aux_lem_25963 (hint h) (of_prime_lem_170 (inv_mem m) aux_decl_168))
    rwa [mul_one, ← aux_eq_lem_7517, ← aux_eq_lem_7517, ← aux_lem_692, ← mul_assoc] at this
  · refine X.eq_of_matrix_complex_lem_169 (aux_lem_11085 m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← aux_eq_lem_12289, ← aux_eq_lem_12289, mul_assoc,
      aux_eq_lem_14076 (aux_lem_11085 m), mul_one]
variable (κ : X.AuxStruct224 e) (aux_sym_2187 : 3 ∣ L)
include κ aux_sym_2187
theorem aux_eq_lem_4562 (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (t : AuxNs2322 e N a a' k α y ξ aux_sym_444 Γ) (t' : AuxNs2322 e N a a' k' α' y ξ aux_sym_444 Γ) (s : aux_sym_79 α y = aux_sym_79 α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.aux_eq_lem_15347 κ.aux_lem_226 aux_sym_2187 u v
  obtain rfl := X.aux_eq_lem_15347 κ.aux_lem_226 aux_sym_2187 u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (aux_decl_168 (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (aux_sym_6833 (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (aux_sym_135 (aux_sym_8218 fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, aux_sym_135, aux_sym_8218, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.aux_eq_lem_10227 Complex.ofRealHom y ▸ congrFun this i))
theorem aux_lem_17054 (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.aux_sym_7508 ξ y E) (u' : a'.aux_sym_7508 aux_sym_444 (aux_sym_79 α y) E')
    (t : AuxNs2322 e N b b' k α y (ξ.comp η) (aux_sym_444.comp η') Γ) (cg : normDef_41 L (aux_sym_4055 p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map aux_sym_444 * (Γ * g.1.map ξ)) :
    AuxNs2322 e N a a' k' α y ξ aux_sym_444 Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.aux_eq_lem_15347 κ.aux_lem_226 l (X.aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o u) v
  obtain rfl := X.aux_eq_lem_15347 κ.aux_lem_226 l (X.aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.eq_of_ring_hom_lem_79, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem aux_lem_27924 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : aux_sym_10430 D D d β) (h' : aux_sym_10430 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : aux_sym_10430 D D (p ^ j) α) (r' : aux_sym_10430 D D (p ^ j) (β' * α * β⁻¹)) (u : AuxNs2322 e N a a' k α' y ξ aux_sym_444 Γ) (cg : normDef_41 L (aux_sym_4055 p α) k) {Γ'}
    (s : Γ' = g'.1.map aux_sym_444 * (Γ * g⁻¹.1.map ξ)) :
    AuxNs2322 e N b b' (aux_sym_4055 p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (aux_sym_79 β y) (ξ.comp η) (aux_sym_444.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.aux_eq_lem_2389 κ.aux_lem_226 aux_sym_2187 o w
  obtain ⟨F', z', s'⟩ := X.aux_eq_lem_2389 κ.aux_lem_226 aux_sym_2187 o' w'
  have cg := aux_lem_30736 cg' (aux_lem_4726 cg)
  have aux_sym_1850 : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_8832 h), mul_assoc]
  have c1 := X.aux_lem_11859 l h h' cg
  have c2 := X.aux_lem_11859 l h' h (aux_sym_2605.2 fun q => aux_lem_10189 (aux_sym_2605.1 cg q) (norm_nonneg _) (aux_eq_lem_12667 k) (aux_eq_lem_12394 r)
    (hint (aux_lem_33225 k) q) (hint (aux_lem_33225 r) q))
  simp only [← aux_eq_lem_7517] at c1
  simp only [← aux_eq_lem_7517, aux_sym_1850] at c2
  refine ⟨X.aux_lem_12350 (mul_right_comm d _ d ▸ aux_lem_5129 (aux_lem_5129 h' k) (aux_lem_33225 h)) (c.mul_left c) (fun q => (aux_sym_2605.1 c1 q).aux_lem_16179 (aux_sym_10707 q _)
    (hint r' q)) fun q => (aux_sym_2605.1 c2 q).aux_lem_16179 (aux_sym_10707 q _) (hint (aux_lem_33225 r') q), c1, F, F', z, ?_, X.eq_of_matrix_complex_lem_169 h ?_⟩
  · rwa [aux_lem_12298, X.aux_eq_lem_1689 h, aux_lem_12298]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map aux_sym_444), mul_assoc Γ, X.eq_of_ring_hom_lem_79, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← aux_eq_lem_12289, ← aux_eq_lem_12289, mul_assoc, aux_eq_lem_14076 h, mul_one]
omit aux_sym_2187
variable (ha : a ∈ e.𝒜 L)
include ha
theorem exists_of_ring_hom_lem_7 (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_7858 : mvpolyDetRingHomDef) (aux_sym_3558 : U.aux_sym_9049) {x : a.R →+* U.S} {w} (s : w ∈ U.aux_sym_4509) (o : a.aux_sym_7508 ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.aux_sym_7508 (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := aux_sym_2745 (aux_sym_8840 κ.aux_sym_7314 _) e1 e2 aux_sym_7858 U
  obtain ⟨i, (u : ε i = 1)⟩ := aux_sym_357 h.1 (aux_lem_7730 U.pad.2.toIsHausdorff aux_sym_3558) (.id _)
  exact aux_lem_12328 ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (aux_decl_349 s).symm) o
theorem eq_of_ring_hom_lem_30 (P : AuxNs4262 p A) {ψ φ x G} (l : Lift p ψ) (l' : AuxNs6498.Lift a φ) (h : AuxNs3051 e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.aux_lem_26778 ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : aux_sym_5046 _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (aux_sym_5684 z (I := ⊥) o ((κ.aux_lem_20795 ha (κ.aux_decl_266 P) t.1 (X.aux_lem_3969 t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem iff_of_ring_hom_coprime_lem (c : d.Coprime p) (h : aux_sym_10430 D D d β) (x : a.R →+* U.S) {φ φ'} (l : AuxNs6498.Lift a φ) (l' : AuxNs6498.Lift b φ') :
    IsUnit (aux_decl_814 e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (aux_decl_814 e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : AuxNs4262 p a.R := ⟨a.aux_sym_6746, a.aux_sym_7045⟩
  have k : ∀ G : aux_sym_5046 _ U.S, IsUnit (aux_decl_814 e.H e.μ G) ↔ IsUnit (aux_decl_814 e.H e.μ (G.map (mk (aux_sym_6695 p U.S)))) := fun G => by
    rw [eq_of_ring_hom_lem_158]; exact ⟨(·.map _), aux_sym_9398 (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.exists_of_ring_hom_lem_8 ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.exists_of_ring_hom_lem_8 hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (aux_sym_6695 p U.S)).comp x)) (κ.aux_lem_32046 ha P l hb c h o u u')
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_30 κ ha P l l u aux_decl_421, eq_of_ring_hom_lem_30 κ hb P l l' u' aux_decl_421] at t
  obtain ⟨s, as, v⟩ := (aux_sym_10933.aux_lem_7800 e ha l).wn
  rw [k, k]
  exact aux_iff_lem_918 (aux_sym_8164 e.toAuxStruct242) aux_decl_421 ⟨_, of_ring_hom_lem_48 as ((mk _).comp x), (congrArg (·.map ((mk (aux_sym_6695 p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [eq_of_ring_hom_lem_222]))⟩ (aux_decl_667 (X.aux_lem_21437 o) ((mk _).comp x)) (det_lem_27 (of_ring_hom_lem_48 (X.aux_lem_6248 o) _))
    (aux_decl_667 (X.aux_lem_21437 o) (((mk _).comp x).comp φ)) (det_lem_27 (of_ring_hom_lem_48 (X.aux_lem_6248 o) _)) t
theorem ext (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : aux_sym_1547 e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), aux_sym_10576 U T π ∧ T.aux_sym_9049 ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := aux_sym_8840 κ.aux_sym_7314 e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := aux_sym_10091 p _ _ U.S η w.1 ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_3667 κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, aux_sym_3558, rfl⟩ := aux_sym_158 (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, aux_sym_3558, congrArg π.comp k, rfl, rfl⟩
theorem of_ring_hom_lem_206 (x : a.R →+* U.S) : aux_sym_6424 a b x (x.comp η) (g.1.map x) :=
  (aux_sym_10933.aux_exists_lem_184 e ha).elim fun _ l => of_ring_hom_lem_64 (aux_sym_10933.aux_lem_7800 e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (aux_sym_7858 : mvpolyDetRingHomDef) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : aux_sym_5046 e.s.N U.S}
omit κ ha hb in
theorem aux_decl_370 (z : U.S →+* A) (s : aux_sym_5046 _ a'.R) (u : aux_sym_5046 e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' aux_sym_7858 aux_sym_2187
theorem eval_exists_of_ring_hom_lem [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (aux_sym_3558 : U.aux_sym_9049) (fa : aux_sym_4940 b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.aux_sym_7508 (z.comp x) y E) ∧ ∃ y E, a'.aux_sym_7508 (z.comp x') y E) :
    ∃ τ, ∃ h : AuxNs2954 p (eval₂Hom U.j τ), ∃ k', aux_sym_4940 a N a' k' (aux_sym_152 U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := aux_sym_205 (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := aux_sym_10933.aux_exists_lem_184 e hb
  obtain ⟨i, aux_sym_9054⟩ := exists_of_ring_hom_lem_9 aux_sym_3558 (𝒪 := fun i => {z | ∃ α y, aux_decl_482 e N α y ∧ AuxNs2322 e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.aux_sym_9054.mono fun z s ⟨α, y, aux_sym_6407, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (aux_decl_349 s)
    obtain ⟨α, rfl, t, h_step_16244⟩ := aux_eq_lem_8833 t (X.aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o u) (X.aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, h_step_16244 aux_sym_6407, aux_lem_17054 κ aux_sym_2187 o o' l u u' t cg (aux_decl_370 _ _ _)⟩)
  exact ⟨_, eval_of_ring_hom_lem_3 κ ha ha X.aux_lem_11220 aux_sym_7858 fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (iff_of_ring_hom_coprime_lem κ ha hb o (Nat.coprime_one_left p) aux_lem_5485 x l lb).2 (fa.nb.2 ψ lb)⟩, aux_sym_9054,
    aux_lem_13614 (aux_lem_13614 (of_ring_hom_lem_206 κ ha hb o x) fa.fl) (of_ring_hom_lem_42 (of_ring_hom_lem_206 κ ha' hb' o' x'))⟩
theorem eval_exists_of_coprime_lem (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : aux_sym_10430 D D d β) (h' : aux_sym_10430 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : aux_sym_10430 D D (p ^ j) α) (r' : aux_sym_10430 D D (p ^ j) (β' * α * β⁻¹)) (fa : aux_sym_4940 a N a' k U x x' G) (cg : normDef_41 L (aux_sym_4055 p α) k) :
    ∃ τ, ∃ h : AuxNs2954 p (eval₂Hom U.j τ), aux_sym_4940 b N b' (aux_sym_4055 p (β' * α * β⁻¹)) (aux_sym_152 U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  refine ⟨_, eval_of_ring_hom_lem_3 κ ha hb o aux_sym_7858 fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (iff_of_ring_hom_coprime_lem κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.aux_sym_9054.mono fun z _ ⟨_, _, aux_sym_6407, u⟩ => ⟨_, _, aux_lem_10414 c h h' aux_sym_6407, aux_lem_27924 κ aux_sym_2187 c l h h' o o' r r' u cg (aux_decl_370 _ _ _)⟩,
    aux_lem_13614 (aux_lem_13614 (of_ring_hom_lem_42 (of_ring_hom_lem_206 κ ha hb o x)) fa.fl) (of_ring_hom_lem_206 κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.aux_eq_lem_2389 κ.aux_lem_226 aux_sym_2187 o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' aux_sym_7858 aux_sym_2187

theorem aux_sym_1110 (aux_sym_7314 : auxDef_6781) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_7858 : mvpolyDetRingHomDef) (aux_sym_8571 : auxDef_13442) (aux_sym_2827 : ringHomDef_107) : auxDef_768 :=
  (((aux_decl_203 aux_sym_7314).aux_decl_400 (Q := fun {D _ _ _} _ => aux_sym_6671.E.AuxStruct65 D) (aux_decl_580 fun D _ _ _ e s _ => (aux_sym_8571 D _ s e.aux_sym_7269).1)).aux_decl_400 aux_sym_2827).mono
    fun {D _ p _} e ⟨⟨κ, aux_sym_6833⟩, aux_sym_2827⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_step_32550, h'⟩ r r'
      M aux_sym_3979 a ha a' ha' ξ aux_sym_444 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ aux_sym_10430 D D d β ∧ aux_sym_10430 D D d β' :=
    ⟨_, cd.mul_left h_step_32550, X.aux_lem_17577 h h'.1, mul_comm d' d ▸ X.aux_lem_17577 h' h.1⟩
  obtain ⟨L, aux_sym_9065, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (aux_sym_3979.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← aux_lem_12298, r, aux_lem_12298] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, aux_eq_lem_8832 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := aux_sym_5928 κ (ξ := z.comp x) hb ha aux_sym_3979 cd h aux_sym_9065 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := aux_sym_5928 κ (ξ := z.comp x') hb' ha' aux_sym_3979 cd h' aux_sym_9065 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, aux_sym_3558, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : aux_sym_1547 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      aux_sym_10576 U T π ∧ T.aux_sym_9049 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, aux_sym_5336, rfl, rfl⟩ := ext κ m hb o aux_sym_10091 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, aux_sym_3558, aux_sym_5555, rfl, rfl⟩ := ext κ m' hb' o' aux_sym_10091 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, aux_sym_3558, congrArg π.comp aux_sym_5336.symm, aux_sym_5555.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.aux_sym_4509 := (hm.aux_sym_4775 w).symm.trans s
  have fa := (aux_sym_2827 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change AuxNs2322 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have aux_sym_2187 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.aux_lem_13786 aux_sym_9065))
  obtain ⟨_, aux_sym_4369, k, fa⟩ := eval_exists_of_ring_hom_lem κ aux_sym_2187 m hb m' hb' aux_sym_7858 (dvd_mul_right _ _) o o' aux_sym_3558 fa fun z j =>
    ⟨exists_of_ring_hom_lem_7 κ m e1 e2 aux_sym_7858 aux_sym_3558 s v z j, exists_of_ring_hom_lem_7 κ m' e1 e2 aux_sym_7858 aux_sym_3558 s v' z j⟩
  have t := aux_lem_17054 κ aux_sym_2187 o o' (dvd_mul_right _ _) v v' t aux_sym_6933 (aux_decl_370 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (aux_sym_2827 L aux_sym_9065 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (aux_decl_349 s)
  obtain ⟨_, e', t', -⟩ := aux_eq_lem_8833 t' v v'
  obtain rfl := aux_eq_lem_4562 κ aux_sym_2187 aux_sym_6833 t t' e'
  obtain ⟨_, _, fa⟩ := eval_exists_of_coprime_lem κ aux_sym_2187 m ha m' ha' aux_sym_7858 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, aux_lem_27924 κ aux_sym_2187 cd l' h h' q q' r r' t aux_sym_6933 (aux_decl_370 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end aux_sym_6671.aux_sym_6390.N

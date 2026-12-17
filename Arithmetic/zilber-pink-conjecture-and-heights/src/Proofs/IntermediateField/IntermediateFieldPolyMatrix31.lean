import Proofs.MvPolynomial.MvpolyMatrixFinrank22
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.MvPolynomial.MvpolyPolyMatrix82
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldValuationRingHomEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 IntermediateField AuxNs924

def submoduleComplexDef_19 (F : ℕ → ℕ) : Prop := ∀ (D : AuxStruct54) 𝔱 R, Top.auxDef_13952 D → aux_sym_5021.AuxNs3992 R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : aux_sym_7836.AuxNs4060 D.n l) (P : aux_sym_5046 D.n ℂ),
  aux_sym_270 H.L (F R) ∧ aux_sym_5021.aux_sym_10453 (F R) P ∧ aux_sym_5566.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, aux_sym_5566.AuxStruct67 H x → P *ᵥ x ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ)))
namespace AuxNs6154
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : AuxStruct54}
theorem aux_lem_30828 {L : MatrixSumStruct n} (h : aux_sym_270 L R) (l : R ≤ R') : aux_sym_270 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem aux_lem_32202 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' := ⟨h.1.trans l, aux_lem_30828 h.2.1 l, fun j => aux_sym_8505 (h.2.2 j) l⟩
theorem aux_lem_11169 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : aux_sym_4729.C.aux_sym_10005 R ρ a) (l : R ≤ R') : aux_sym_4729.C.aux_sym_10005 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem aux_lem_30790 {C : D.AuxNs171} {s K N} {a : AuxNs6498.DerivationMatrixDetStruct C s K N} (h : aux_sym_4729.C.AuxNs2430 R a) (l : R ≤ R') : aux_sym_4729.C.AuxNs2430 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, aux_sym_4729.K.P.aux_lem_13039 p.2.2 l⟩, ⟨aux_sym_8505 q.1 l, q.2⟩, aux_lem_11169 u l, fun i => aux_lem_11169 (v i) l,
    fun b => ⟨(w b).1, fun i => aux_lem_11169 ((w b).2.1 i) l, fun i => aux_lem_11169 ((w b).2.2 i) l⟩⟩
theorem aux_lem_22901 {C : D.AuxNs171} {g : AuxStruct292 D C} (h : aux_sym_4881 R g) (l : R ≤ R') : aux_sym_4881 R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨aux_lem_32202 a l, b.trans l, aux_lem_30828 c l, aux_lem_30828 d l, fun i j => aux_sym_8505 (e i j) l, f.trans l, fun x y => aux_lem_30790 (k x y) l⟩
theorem aux_lem_19932 {q : ℚ} (h : aux_sym_1701 R q) : aux_sym_1701 R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem aux_lem_1861 {z : ℂ} (h : aux_sym_1701 R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem aux_sym_4680 (aux_sym_1298 : K.ringHomComplexNormDef) {U : aux_sym_5898 n} (h : aux_sym_5021.aux_sym_5784 R U) (l : R.factorial * R ≤ R') : aux_sym_2902.AuxNs4273 U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (aux_sym_1298 R _ (aux_lem_19932 (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, aux_sym_7755, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem aux_sym_10656 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := (AuxNs4961.aux_sym_151 le_rfl).trans (g.le R)
theorem aux_le_lem_3286 (g : AuxStruct114 F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ aux_sym_8270 F R := Function.monotone_iterate_of_id_le (aux_sym_10656 g) h R
theorem aux_sym_8675 (g : AuxStruct114 F) (aux_sym_1298 : K.ringHomComplexNormDef) {c 𝔱} (h : aux_sym_5021.AuxNs3992 R D c 𝔱) : M.aux_sym_3305 D c 𝔱 (F R) :=
  ⟨aux_lem_32202 h.1 (aux_sym_10656 g R), h.2.1, fun j => aux_sym_8505 (h.2.2.2 j.1) (aux_sym_10656 g R), aux_sym_4680 aux_sym_1298 h.2.2.1
    ((AuxNs4961.up (AuxNs4961.aux_sym_255 h.1.1 (AuxNs4961.aux_sym_3081 (j := 0) h.1.1 le_rfl) (AuxNs4961.aux_sym_151 le_rfl))).trans (g.le R))⟩
theorem aux_sym_35 {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem aux_lem_8255 {S : aux_sym_10109} (g : AuxStruct114 F) (aux_sym_1298 : K.ringHomComplexNormDef) (aux_sym_4696 : K.auxDef_9620) (aux_sym_7314 : auxDef_6781) (nm : ∀ D R, aux_sym_2788 D R → (S.C D).r 3 ≤ F R)
    (sl : aux_sym_5021.auxDef_3777 F) {G : ℕ → ℕ} (aux_sym_8571 : submoduleComplexDef_19 G) (aux_sym_8265 : ∀ R, G R ≤ F^[4] R)
    (mod : M.auxDef_229 F S fun R 𝒢 => ∀ a ∈ 𝒢, aux_sym_4729.C.AuxNs2430 R a) (all : M.auxDef_8567 F S) :
    primeComplexDef (aux_sym_8270 F) S := fun D R sd aux_sym_10991 => by
  obtain ⟨𝔱, b⟩ := (sl D R sd aux_sym_10991).1
  have aux_sym_6691 := aux_sym_8675 g aux_sym_1298 b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, aux_sym_1252, h5, aux_sym_10106, s2, aux_sym_7098, aux_sym_9858, h7, h_step_21241⟩ :=
    mod D _ 𝔱 1 _ aux_sym_6691 one_pos (le_trans (by norm_num) aux_sym_6691.1.1)
  obtain ⟨l₀, H₀, P₀, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_sym_8571 D 𝔱 _ aux_sym_10991 b
  have aux_sym_5355 := And.intro aux_sym_9946 (And.intro aux_sym_3185 (And.intro (fun i j => aux_lem_1861 (aux_sym_1112 i j)) aux_sym_8362))
  have u := aux_sym_8265 (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (aux_sym_10656 g) (by omega : 0 ≤ 4) _
  have aux_sym_8753 : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (aux_sym_10656 g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, aux_sym_7014, -, aux_sym_6603, -⟩ := aux_sym_4696 _ {z | aux_sym_1701 (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have aux_sym_2634 := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.aux_sym_10787 (F^[4] (F R))) => aux_sym_35 h a (aux_sym_6603.ge ha)
  have aux_sym_619 := fun σ h a (ha : a ∈ K) => aux_sym_2634 σ h a (adjoin.mono ℚ _ _ (fun _ y => aux_sym_8505 y aux_sym_8753) (aux_sym_7098 ha))
  have t1 : F R ≤ aux_sym_8270 F R := aux_le_lem_3286 (k := 1) g (by omega)
  have aux_sym_9222 : F (F (F R)) ≤ aux_sym_8270 F R := aux_le_lem_3286 (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, aux_sym_10106, h7⟩, l₀, H₀, P₀, aux_sym_5355⟩, ζ, aux_lem_22901 ⟨aux_lem_32202 b.1 u0,
    (nm D R sd).trans u0, aux_lem_30828 s1 aux_sym_8753, aux_lem_30828 m1 u, fun i j => aux_sym_8505 (aux_sym_1112 i j) u, s2.trans aux_sym_8753,
    fun a y => aux_lem_30790 (aux_sym_9858 a y) aux_sym_8753⟩ (aux_le_lem_3286 (k := 5) g (by omega)),
    aux_sym_8505 aux_sym_7014 ((AuxNs4961.aux_le_lem_8047 (by omega)).trans ((g.le _).trans (aux_le_lem_3286 (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_step_23813, w, aux_sym_3482, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := aux_sym_7314.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_step_23813, w, aux_sym_3482, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_step_21241 p (by omega) w).2 fun a ha aux_sym_6589 => e.aux_sym_117.2 (by
    have := (v'.fr a).2 ((aux_sym_3482 a).1 aux_sym_6589)
    rwa [aux_sym_619 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(aux_sym_7314.2 p e).2.2.1.2, v', h_step_23813, aux_sym_3482⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, aux_sym_10106, h7⟩, l₀, H₀, P₀, aux_sym_5355, δ, 𝒜, Φ, ⟨n0, aux_sym_619 _ hz, fun i j =>
    aux_sym_2634 _ hz _ (subset_adjoin _ _ (aux_sym_8505 (aux_sym_1112 i j) u))⟩, sp, cr, a.1, a.2, aux_sym_1252⟩, rfl, rfl⟩

end AuxNs6154
end aux_sym_4729.AuxNs5718

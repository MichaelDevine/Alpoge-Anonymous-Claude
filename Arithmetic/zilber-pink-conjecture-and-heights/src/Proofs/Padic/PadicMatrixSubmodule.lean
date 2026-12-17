import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.Ab
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4958 PadicInt aux_sym_6671.AuxNs2111.M
open aux_sym_9078 (AuxNs196 toR aux_sym_345 aux_sym_822 aux_sym_6975)
open E (AuxStruct297)
open AuxNs2111 (aux_sym_5908 aux_sym_7954 aux_decl_331)
open aux_sym_2902.AuxNs2056 (aux_sym_74 eq_of_ring_hom_lem_126 aux_eq_lem_14167)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} {U V : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g}
  {σ σ' : aux_sym_5908} {a : aux_sym_5046 D.n ℤ_[l]} {b b' : AuxNs196 g ℤ_[l]} {k k' : AuxStruct297} (P : aux_sym_360 l)

def aux_sym_5923 (j : ℕ) : AuxNs196 g ℤ_[l] →+* AuxNs196 g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma aux_eq_lem_9015 (h : ∀ j, aux_sym_5923 j b = aux_sym_5923 j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma aux_eq_lem_5919 {j : ℕ} (h : aux_sym_5923 j b = aux_sym_5923 j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def aux_sym_5618 (σ : aux_sym_5908) (τ : aux_sym_9078.aux_sym_3628 g) (b : AuxNs196 g ℤ_[l]) : Prop :=
  ∃ v, aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ ∀ j, aux_sym_5923 j b = aux_sym_9078.aux_sym_7320.aux_sym_3555 _ (v (l ^ j))
lemma aux_lem_12302 {v} (m : aux_sym_9078.AuxNs1714 σ τ τ v) : ∃ b : AuxNs196 g ℤ_[l], ∀ j, aux_sym_5923 j b = aux_sym_9078.aux_sym_7320.aux_sym_3555 _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.aux_sym_6375 _ _ aux_decl_188 (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459)
include l1 aux_sym_1247
lemma aux_lem_5135 (h : aux_sym_5618 σ τ b) {v} (m : aux_sym_9078.AuxNs1714 σ τ τ v) (c : aux_sym_9078.AuxNs1940 3 (v 3) 1) (j : ℕ) : aux_sym_5923 j b = aux_sym_9078.aux_sym_7320.aux_sym_3555 _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (aux_eq_lem_12341 l1 aux_sym_1247 m h.1 c h.2.1 aux_decl_188)
lemma hom (i : C.AuxStruct101 k y) (le : k ≤ k') (h : ∀ σ ∈ aux_sym_2949 k', ∃ v, aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1) :
    ∃ (a : aux_sym_2949 k' →* aux_sym_5046 D.n ℤ_[l]) (b : aux_sym_2949 k' →* AuxNs196 g ℤ_[l]), ∀ σ, aux_sym_7954 C σ.1 y y (a σ) ∧ aux_sym_5618 σ.1 τ (b σ) := by
  choose a ha using fun σ : aux_sym_2949 k' => exists_of_subfield_complex_lem (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : aux_sym_2949 k' => h σ σ.2
  choose b hb using fun σ => aux_lem_12302 (l := l) (v1 σ)
  have o := (aux_sym_9078.AuxNs6879.aux_sym_1992 l1 aux_sym_1247 g).2 1 τ (v1 1).src (.inl (aux_sym_9078.aux_sym_7320.aux_iff_lem_503.2 rfl))
  rw [(aux_sym_1247 g).1, show aux_sym_345 (1 : aux_sym_9078.aux_sym_5458 g).1 = 1 from Matrix.map_one _ rfl rfl, ((aux_sym_1247 g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, aux_eq_lem_15964 (ha 1) (by simpa [aux_sym_10665.P.aux_sym_324] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    aux_eq_lem_15964 (ha _) (aux_lem_581 (ha σ') (ha σ))⟩, ⟨⟨b, aux_eq_lem_9015 fun j => (aux_lem_5135 l1 aux_sym_1247 ⟨_, v1 1, v2 1, hb 1⟩ o (aux_sym_9078.aux_sym_7320.aux_iff_lem_503.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => aux_eq_lem_9015 fun j => (aux_lem_5135 l1 aux_sym_1247 ⟨_, v1 _, v2 _, hb _⟩
        ((aux_sym_9078.AuxNs6879.aux_sym_1992 l1 aux_sym_1247 g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (aux_sym_9078.aux_sym_7320.aux_iff_lem_503.2 (by
          rw [map_mul, aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 (v2 σ), aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def aux_sym_4731 : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma aux_mem_lem_1356 (a : ℤ_[l]) : aux_sym_4731 P a ∈ P.O := (P.int a).2 a.2
lemma aux_sym_10299 (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma zmod_iff_lem_25 {N : ℕ} {x z : aux_sym_3583 n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ aux_sym_10120 (ZMod N) x = aux_sym_10120 (ZMod N) z := aux_sym_2902.AuxNs4837.aux_iff_lem_1919
omit hl in
lemma aux_eq_lem_15750 (R : Type) [CommRing R] (A : aux_sym_5046 n ℤ) (x : aux_sym_3583 n ℤ) : aux_sym_10120 R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ aux_sym_10120 R x := aux_eq_lem_2050 _ A x
lemma aux_sym_27 {j : ℕ} {w : aux_sym_5046 D.n ℤ} (h : aux_sym_3555 j a = aux_sym_8374 _ w) (x : aux_sym_3583 D.n ℤ) : toZModPow j ∘ (a *ᵥ aux_sym_10120 ℤ_[l] x) = aux_sym_10120 _ (w *ᵥ x) := by
  rw [aux_eq_lem_2050, eq_of_ring_hom_lem_51, aux_eq_lem_15750]
  exact congrArg (· *ᵥ _) h
lemma aux_sym_10618 {x z : aux_sym_3583 n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma complex_eq_lem_216 (a : aux_sym_5046 n ℤ_[l]) (x : aux_sym_3583 n ℤ) : a.map (aux_sym_4731 P) *ᵥ aux_sym_10120 ℂ x = aux_sym_4731 P ∘ (a *ᵥ aux_sym_10120 _ x) := by rw [aux_eq_lem_2050, eq_of_ring_hom_lem_51]; rfl
lemma aux_decl_445 (aux_sym_8463 : aux_sym_2902.auxDef_10222) (t : D.AuxNs458 U y) (m : aux_sym_7954 C σ y y a) : aux_sym_13 U ≤ (aux_sym_13 U).comap (a.map (aux_sym_4731 P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_279 U
  refine complex_iff_of_submodule_lem.2 fun x hx => ?_
  have e : aux_decl_54 Q *ᵥ a *ᵥ aux_sym_10120 ℤ_[l] x = a *ᵥ aux_sym_10120 ℤ_[l] x := aux_sym_10618 fun j => by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_8463 D C σ y w U m t _ (aux_decl_188 (p := l) (j := j)) x hx
    rw [aux_eq_lem_2050, aux_sym_27 (r j), zmod_iff_lem_25.1 aux_sym_619, ← aux_sym_3555, aux_eq_lem_4113]
    exact (aux_eq_lem_15750 _ Q z).symm.trans (congrArg _ (aux_sym_1492 z aux_sym_7014))
  change a.map (aux_sym_4731 P) *ᵥ aux_sym_10120 ℂ x ∈ aux_sym_13 U
  rw [complex_eq_lem_216, ← e, aux_eq_lem_2050, pi_eq_sum_univ' (aux_sym_4731 P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← aux_sym_10830 (Int.castRingHom ℂ), show (aux_sym_4731 P).mapMatrix (aux_decl_54 Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (aux_sym_4731 P) _, ← aux_eq_lem_2050]
  exact complex_iff_of_submodule_lem.1 le_rfl _ (aux_sym_1323 _)
lemma comap_le_lem (t1 : auxDef_10135) (m : aux_sym_7954 C σ y y a) : aux_sym_13 (aux_sym_5578 y) ≤ (aux_sym_13 (aux_sym_5578 y)).comap (a.map (aux_sym_4731 P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine complex_iff_of_submodule_lem.2 fun x hx => ?_
  change a.map (aux_sym_4731 P) *ᵥ aux_sym_10120 ℂ x ∈ aux_sym_13 (aux_sym_5578 y)
  rw [complex_eq_lem_216, show a *ᵥ aux_sym_10120 ℤ_[l] x = aux_sym_10120 ℤ_[l] x from aux_sym_10618 fun j => by
    rw [aux_sym_27 (r j), eq_of_ring_hom_lem_51]
    exact zmod_iff_lem_25.1 fun i => t1 D C σ y w m' x (aux_iff_lem_1689.1 (aux_sym_7515 hx.2) y (aux_lem_32166 (aux_mem_lem_710 m).1).2.2) _ i aux_decl_188, eq_of_ring_hom_lem_51]
  exact complex_iff_of_submodule_lem.1 le_rfl _ hx
lemma norm_iff_lem_11 {j : ℕ} {a b : aux_sym_5046 n ℤ_[l]} : (∀ i i', ‖aux_decl_331 a i i' - aux_decl_331 b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ aux_sym_3555 j a = aux_sym_3555 j b := by
  rw [norm_iff_lem_12, _root_.zpow_neg, zpow_natCast]; rfl
lemma comap_le_lem_12 (s : σ ∈ aux_sym_2949 k) (m : aux_sym_7954 C σ y y a) : aux_sym_284 C k y P ≤ (aux_sym_284 C k y P).comap (a.map (aux_sym_4731 P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = aux_decl_331 G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := aux_lem_4047 m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (aux_lem_581 (aux_lem_581 m₁ (mk_iff.2 ⟨u, m', fun j => ((norm_iff_lem_11 (b := aux_decl_54 _)).1 (t j)).trans (aux_eq_lem_4113 _)⟩)) m)
  have q : ∀ a b : aux_sym_5046 D.n ℤ_[l], aux_decl_331 (a * b) = aux_decl_331 a * aux_decl_331 b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have aux_sym_1323 : aux_decl_331 (1 : aux_sym_5046 D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : aux_decl_331 a * aux_decl_331 a' = 1 := by rw [← q, e, aux_sym_1323]
  refine Submodule.subset_span ⟨w, _, aux_decl_331 a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ aux_sym_2949 k from s') (inv_mem s)), m₂⟩,
    fun j => (norm_iff_lem_11 (b := aux_decl_54 _)).2 ((r j).trans (aux_eq_lem_4113 _).symm), ⟨?_, ?_⟩, (aux_eq_lem_2050 P.j (aux_decl_331 a) x).symm⟩
  · rw [← aux_sym_1323] at g1 ⊢
    exact norm_iff_lem_11.2 (by rw [map_mul, map_mul, norm_iff_lem_11.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (aux_decl_331 a *ᵥ x) = aux_decl_331 a * ad D.L ℚ_[l] x * aux_decl_331 a' from (aux_lem_29620 Coe.ringHom (aux_lem_3959 m).2).aux_eq_lem_13733 e' x]
  convert (g2.mul_left (aux_decl_331 a)).mul_right (aux_decl_331 a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show aux_decl_331 (a * (G * a')) - 1 = aux_decl_331 a * (aux_decl_331 G - 1) * aux_decl_331 a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma aux_lem_30431 : aux_sym_13 (U ⊔ V) = aux_sym_13 U ⊔ aux_sym_13 V := le_antisymm (aux_lem_4604 fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [aux_eq_lem_16176, aux_lem_28124, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma aux_sym_10934 (aux_sym_8463 : aux_sym_2902.auxDef_10222) (t1 : auxDef_10135) (d : AuxNs998 y U V) (s : σ ∈ aux_sym_2949 k) (m : aux_sym_7954 C σ y y a) :
    aux_sym_9323 C k y P ⊔ aux_sym_13 V ≤ (aux_sym_9323 C k y P ⊔ aux_sym_13 V).comap (a.map (aux_sym_4731 P)).mulVecLin := by
  have aux_sym_6786 : ∀ {A B : aux_sym_10453 D.n ℂ}, A ≤ A.comap (a.map (aux_sym_4731 P)).mulVecLin → B ≤ B.comap (a.map (aux_sym_4731 P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (aux_sym_4731 P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine aux_sym_6786 ?_ (aux_decl_445 P aux_sym_8463 d.1.1 m)
  rw [aux_sym_9323, ← d.2.2.1, aux_lem_30431]
  exact inf_le_inf (aux_sym_6786 (aux_decl_445 P aux_sym_8463 d.1.1 m) (aux_decl_445 P aux_sym_8463 d.2.1 m)) (aux_sym_6786 (comap_le_lem_12 P s m) (comap_le_lem P t1 m))
omit hl in
lemma aux_sym_5846 {m : ℕ} (h : ∀ a, aux_sym_7755 a ∈ U → ∃ A, aux_sym_345 A = (m : ℚ) • ρ (aux_sym_7755 a)) : ∃ B : Fin D.n → AuxNs196 g ℤ,
    (∀ a, aux_sym_7755 a ∈ U → aux_sym_345 (aux_sym_74 ℤ B a) = (m : ℚ) • ρ (aux_sym_7755 a)) ∧ ∀ x ∈ aux_sym_13 U, aux_sym_74 ℂ B x = (m : ℂ) • aux_sym_6249 ρ ℂ x := by
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_279 U
  choose B hB using fun i => h _ (aux_sym_1323 (Pi.single i 1))
  have e : ∀ a, aux_sym_7755 a ∈ U → aux_sym_345 (aux_sym_74 ℤ B a) = (m : ℚ) • ρ (aux_sym_7755 a) := fun a p => by
    rw [aux_sym_2902.AuxNs2056.aux_eq_lem_10359, ← congrArg (fun a => ρ (aux_sym_7755 a)) (aux_sym_1492 a p), aux_sym_2902.aux_eq_lem_11509]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (aux_sym_2902.aux_sym_3395 Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, aux_sym_2902.AuxNs2056.aux_eq_lem_14652, hB, aux_sym_2902.aux_eq_lem_11509, show aux_sym_7755 (Pi.single i 1) = _ from aux_sym_10830 (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (complex_iff_of_submodule_lem (W := LinearMap.eqLocus (aux_sym_74 ℂ B) ((m : ℂ) • aux_sym_6249 ρ ℂ))).2 fun a p => ?_⟩
  change aux_sym_74 ℂ B _ = (m : ℂ) • aux_sym_6249 ρ ℂ _
  rw [aux_sym_10120, ← eq_of_ring_hom_lem_126, ← aux_sym_10120, ← complex_eq_lem_20, complex_eq_lem_441, aux_eq_lem_6151]
  ext i j
  simpa [aux_sym_345] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma aux_eq_lem_7824 (aux_sym_8463 : aux_sym_2902.auxDef_10222) (t : D.AuxNs458 U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, aux_sym_7755 a ∈ U → ∃ A, aux_sym_345 A = (m : ℚ) • ρ (aux_sym_7755 a))
    (aux_sym_9440 : aux_sym_7954 C σ y y a) {u v} (mu : C.AuxNs1714 σ y y u) (hb : ∀ j, aux_sym_5923 j b = aux_sym_9078.aux_sym_7320.aux_sym_3555 _ (v (l ^ j))) (aux_sym_4870 : AuxNs449 U ρ u v) :
    ∀ x ∈ aux_sym_13 U, b.map (aux_sym_4731 P) * aux_sym_6249 ρ ℂ x = aux_sym_6249 ρ ℂ (a.map (aux_sym_4731 P) *ᵥ x) * b.map (aux_sym_4731 P) := fun x hx => by
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5846 h
  obtain ⟨d, d0, aux_sym_4870⟩ := aux_sym_4870
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← aux_sym_6691 x hx, ← smul_mul_assoc, ← aux_sym_6691 (a.map (aux_sym_4731 P) *ᵥ x) (aux_decl_445 P aux_sym_8463 t aux_sym_9440 hx)]
  refine (complex_iff_of_submodule_lem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (aux_sym_4731 P)) ∘ₗ aux_sym_74 ℂ B) (LinearMap.mulRight ℂ (b.map (aux_sym_4731 P)) ∘ₗ
    aux_sym_74 ℂ B ∘ₗ (a.map (aux_sym_4731 P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * aux_sym_74 _ B (aux_sym_10120 _ x)) = d • (aux_sym_74 _ B (a *ᵥ aux_sym_10120 _ x) * b) := (aux_eq_lem_9015 fun j => by
    have aux_sym_3759 := Nat.mul_pos d0 (aux_decl_188 (p := l) (j := j))
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_8463 D C σ y u U mu t _ aux_sym_3759 x hx
    have c : ∀ x, aux_sym_7755 x ∈ U → aux_sym_7755 (m • x) ∈ U ∧ aux_sym_345 (d • aux_sym_74 ℤ B x) = (d : ℚ) • ρ (aux_sym_7755 (m • x)) := fun x p => by
      rw [show aux_sym_7755 (m • x) = (m : ℚ) • aux_sym_7755 x from funext fun i => by simp [aux_sym_7755], map_smul, ← aux_sym_8407 x p]
      exact ⟨U.smul_mem _ p, aux_sym_9078.AuxNs6879.aux_eq_lem_8133 d _⟩
    have := aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 (aux_sym_4870 _ aux_decl_188 _ _ _ _ (c x hx).1 (c z aux_sym_7014).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (aux_sym_619 i).mul_left m) (c x hx).2 (c z aux_sym_7014).2)
    have r : ∀ x, aux_sym_5923 j (aux_sym_74 _ B x) = aux_sym_74 _ B (toZModPow (p := l) j ∘ x) := fun x => eq_of_ring_hom_lem_126 _ x
    have r' : ∀ x, aux_sym_9078.aux_sym_7320.aux_sym_3555 (l ^ j) (aux_sym_74 _ B x) = aux_sym_74 _ B (aux_sym_10120 _ x) := fun x => eq_of_ring_hom_lem_126 _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, eq_of_ring_hom_lem_51] at this ⊢
    rwa [aux_sym_27 (aux_lem_22748 aux_sym_9440 mu aux_sym_3759 (dvd_mul_left _ _) aux_sym_2902.aux_sym_6933), zmod_iff_lem_25.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (aux_sym_619 i)])
  replace e : b * aux_sym_74 _ B (aux_sym_10120 _ x) = aux_sym_74 _ B (a *ᵥ aux_sym_10120 _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (aux_sym_4731 P) * aux_sym_74 ℂ B (aux_sym_10120 ℂ x) = aux_sym_74 ℂ B (a.map (aux_sym_4731 P) *ᵥ aux_sym_10120 ℂ x) * b.map (aux_sym_4731 P)
  rw [complex_eq_lem_216, ← eq_of_ring_hom_lem_51 (aux_sym_4731 P), ← eq_of_ring_hom_lem_126, ← eq_of_ring_hom_lem_126, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma aux_sym_9845 {M : Submodule ℤ_[l] (AuxNs196 g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, aux_sym_5923 j b = aux_sym_5923 j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := AuxNs196 g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := aux_eq_lem_5919 e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def aux_sym_5458 (t : ℕ) : Prop := aux_sym_9078.AuxNs313 (ρ '' U) t ∧ ∀ A, aux_sym_345 A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ w = v N}, aux_sym_9078.AuxNs1940 N (t • A) B
lemma aux_sym_4680 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) {t : ℕ} (h : aux_sym_5458 U ρ τ k t) {W : Submodule P.O (AuxNs196 g ℂ)}
    (w : ∀ σ ∈ aux_sym_2949 k, ∀ v, aux_sym_9078.AuxNs1714 σ τ τ v → ∃ b, aux_sym_5618 σ τ b ∧ b.map (aux_sym_4731 P) ∈ W) :
    ∀ x ∈ aux_sym_13 U, matrixDef_318 P.O (aux_sym_6249 ρ ℂ x) → (t : ℂ) • aux_sym_6249 ρ ℂ x ∈ W := fun x hx o => by
  let φ : AuxNs196 g ℚ →ₗ[ℚ] aux_sym_6975 g × aux_sym_6975 g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_279 (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (AuxNs196 g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (aux_sym_4731 P).mapMatrix, fun c b m => show (c • b).map (aux_sym_4731 P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (aux_sym_4731 P) c b (map_mul (aux_sym_4731 P))) (W.smul_mem ⟨_, aux_mem_lem_1356 P c⟩ m)⟩
  have r : ∀ j A, aux_sym_5923 j ((Int.castRingHom ℤ_[l]).mapMatrix A) = aux_sym_9078.aux_sym_7320.aux_sym_3555 (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, aux_sym_345 A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := aux_sym_9845 fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (aux_decl_188 (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (aux_sym_5923 j).toAddMonoidHom).comap
        (aux_sym_9078.aux_sym_7320.aux_sym_3555 (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, aux_lem_5135 l1 aux_sym_1247 p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (aux_sym_4731 P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (aux_sym_4731 P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : aux_sym_6249 ρ ℂ x = ∑ q : aux_sym_6975 g × aux_sym_6975 g, aux_sym_6249 ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := aux_sym_9078.AuxNs6879.aux_lem_18546 (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [aux_sym_345] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (aux_sym_1492 (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [complex_eq_lem_441, aux_eq_lem_6151, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := aux_sym_1323 (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [aux_sym_345])⟩)

end aux_sym_6671.aux_sym_3199.Ab

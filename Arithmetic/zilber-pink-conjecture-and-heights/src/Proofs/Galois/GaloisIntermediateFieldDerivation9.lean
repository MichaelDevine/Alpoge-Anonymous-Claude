import Proofs.Derivation.DerivationMvpolyPoly60

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.X
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

abbrev aux_sym_9049 {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  AuxNs188 (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev aux_sym_8743 {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) aux_sym_4014 k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def AuxNs2220 (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → aux_sym_8743 k a t →
  (∀ O, aux_sym_10278.AuxNs789 t O → a ∈ O) → AuxNs6603 t 2 (Real.exp B) a → aux_sym_9049 (B + c * k) k a t
def aux_sym_9784 (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, aux_sym_9152 Q t (x i)) → aux_sym_9152 Q x f → aux_sym_9152 ((Q + 2) ^ c) t f
variable {c₃ h_step_17870 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem aux_sym_216 {e e' m m' : ℕ} (h : e' = e) (pt : AuxNs5672 e c₃) (cl : AuxNs2220 e c₄) (rk : aux_sym_9784 h_step_17870) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = aux_decl_203 t ⊔ .closure (.range b))
    (hb : ∀ i, aux_sym_9152 Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (aux_sym_3308 : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ aux_sym_3994 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (aux_sym_6360 : aux_sym_5128 q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ aux_sym_1830 B d) (h_step_42966 : d' ≠ 0 ∧ aux_sym_1830 B d') (aux_sym_3888 : aux_sym_9049 B m (d * G) x) (h_step_175 : aux_sym_9049 B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (aux_sym_9284 : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (aux_decl_203 t) y → aux_sym_9152 Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : aux_sym_2118 a₁ μ) (aux_sym_9368 : aux_sym_2118 a₂ ((Q + (Q₂ + 2) ^ h_step_17870 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (aux_decl_203 t) A → aux_sym_8743 w A t) :
    aux_sym_9049 (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have aux_sym_569 := fun j => aux_le_lem_8579 (aux_mem_lem_1186 (t := t) j)
  have FS : F ≤ aux_sym_2554 t := hF ▸ sup_le aux_le_lem_8579 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; mem_of_mvpoly_poly_lem_7 a (fun m => (c m).2) aux_sym_569 z))
  have aux_sym_3964 : ∀ y ∈ E, y ∈ aux_sym_2554 t := fun y k => mem_of_subfield_complex_lem_3 FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have aux_sym_4665 := fun j => aux_sym_3964 _ (hx j).1
  have aux_sym_8429 : (Matrix.of fun i j => δ i (x j)).det ∈ aux_sym_2554 t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      GaloisIntermediateFieldNs12.aux_sym_472 _ (fun a k => ⟨aux_le_lem_8579 k, aux_le_lem_8579 (GaloisIntermediateFieldNs12.mem_of_complex_lem_71 du _ a k)⟩) (aux_sym_4665 j) (aux_iff_lem_441.1 (aux_sym_4665 j)))
  have aux_sym_3673 : K ∈ aux_sym_2554 t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem aux_sym_8429 _)
    (mem_of_complex_lem_27 aux_sym_3888 (Set.mem_univ ()) d0 (Fin.cases (one_mem _) aux_sym_4665))) _) (pow_mem (mem_of_complex_lem_27 h_step_175 (Set.mem_univ ()) h_step_42966 (Fin.cases (one_mem _) aux_sym_569)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga aux_sym_3308 (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (aux_iff_lem_441.1 (mul_mem aux_sym_3673 (aux_sym_4665 j))), r1 0 _ (mul_one K).symm (aux_iff_lem_441.1 aux_sym_3673)⟩) (aux_lem_21178 0 1 K0 (by simp) aux_sym_9284), (hx j).2⟩) aux_sym_6360
  have i := r2 (aux_iff_lem_441.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (aux_mem_lem_2507 (aux_sym_3395 d0.2.1))) _) (pow_mem (aux_mem_lem_2507 (aux_sym_3395 h_step_42966.2.1)) _))
    (mul_mem aux_sym_3673 (pow_mem (aux_sym_3964 _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, aux_sym_1247⟩ := of_complex_lem_918 h_step_175 (Set.mem_univ ())
  have h_step_15089 : ∀ O, aux_sym_10278.AuxNs789 t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (GaloisIntermediateFieldNs12.aux_decl_181 o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((AuxNs517.aux_sym_294 du).restrictScalars (algebraMap ℚ aux_sym_4014).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (h_step_15089 O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have aux_sym_5336 : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast aux_sym_9368.2) (Real.exp_pos _).le)
  have aux_sym_5555 : ‖φ (d' * G')‖ ≤ Real.exp B := (aux_sym_1247 φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have aux_sym_3657 := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem aux_lem_32614 {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : AuxNs188 Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : aux_sym_9049 B k (d * (G y / s y 0 ^ k)) (aux_sym_10778 (s y)) :=
  of_complex_lem_536 h m (s y 0)⁻¹ (by ring) fun j => (eq_of_complex_lem_1094 n j).trans (div_eq_inv_mul _ _)
theorem aux_lem_11453 {e e' k : ℕ} (h : e' = e) (pt : AuxNs5672 e c₃) (cl : AuxNs2220 e c₄) (rk : aux_sym_9784 h_step_17870) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ aux_sym_4014) (a' : ∀ j i, A' j i ∈ aux_sym_4014)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (h_step_51066 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (aux_sym_9461 : J ≠ 0) (aux_sym_6713 : l * W ^ w ≠ 0) (h_step_34184 : l' * W' ^ (k + 1) ≠ 0)
    (v : aux_sym_197 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : aux_sym_197 s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (aux_sym_53 z') ℂ, FiniteDimensional (aux_sym_53 z') E ∧ IsGalois (aux_sym_53 z') E ∧
      Module.finrank (aux_sym_53 z') E ∣ ν ∧ aux_sym_53 z ≤ E.toSubfield) (hb : ∀ i, aux_sym_9152 Q' (aux_sym_10778 s') (z' i / s' 0)) {q} (q0 : ∀ j, aux_sym_3994 (aux_sym_10778 s) (q j) ≠ 0)
    (aux_sym_9805 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (aux_sym_6360 : aux_sym_5128 q (aux_sym_10778 s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ aux_sym_1830 B d) (h_step_42966 : d' ≠ 0 ∧ aux_sym_1830 B d')
    (aux_sym_3888 : aux_sym_9049 B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (aux_sym_10778 s))
    (h_step_175 : aux_sym_9049 B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (aux_sym_10778 s')) (aux_sym_9284 : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (aux_decl_203 (aux_sym_10778 s')) f → aux_sym_9152 Q₂ (aux_sym_10778 s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : aux_sym_2118 a₁ μ) (aux_sym_9368 : aux_sym_2118 a₂ ((Q + Q' + (Q₂ + 2) ^ h_step_17870 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (aux_decl_203 (aux_sym_10778 s')) (f / s' 0 ^ w) → aux_sym_8743 w (f / s' 0 ^ w) (aux_sym_10778 s')) :
    AuxNs188 (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := aux_decl_343 (l' := l') (w' := k + 1) h ξ s0 h_step_51066 v v' aux_sym_6713 (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul h_step_34184))
  obtain ⟨a1, a2, -⟩ := aux_lem_2735 a z u s0
  have aux_sym_7933 := left_ne_zero_of_mul aux_sym_6713
  have h_step_44865 := left_ne_zero_of_mul h_step_34184
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at aux_sym_6360
  exact of_complex_lem_536 (aux_sym_216 h pt cl rk du (aux_lem_2735 a' z' u' h_step_51066).2.2 (fun i => aux_lem_13630 (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (aux_sym_9805 j).1.trans (Nat.le_add_right Q Q'), (aux_sym_9805 j).2⟩) (le (a1 i)) aux_sym_6360 d0 h_step_42966 aux_sym_3888 h_step_175 (by
      simp [aux_sym_9461, aux_sym_7933, h_step_44865, s0, h_step_51066]) hK aux_sym_9284 (fun j f u => r1 j f (by rw [u, eq_of_complex_lem_1094 s0]; field_simp; ring)) hμ x1 aux_sym_9368 (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ h_step_51066)).symm fun j => by rw [eq_of_complex_lem_1094 h_step_51066, mul_div_cancel₀ _ h_step_51066]
variable {D D' : AuxStruct54} {M M' M'' L Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {z' : aux_sym_3583 D'.n ℝ → Fin r' → ℂ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {β' : Fin (aux_decl_190 D') → aux_sym_3583 D'.n ℂ} {lam h_step_53604 : ℂ}
theorem of_complex_option_lem_4 {κ : Type} {a} {s : _ → κ → ℂ} (h : D.aux_sym_8435 a) (h' : ∀ j, D.aux_sym_8435 (s · j)) (o : Option κ) : D.aux_sym_8435 fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem of_complex_lem_818 {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) (h' : ∀ j, D.aux_sym_8435 (s' · j)) (o) :
    D.aux_sym_8435 fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem of_complex_option_lem_15 {cd} (lam : ℂ) (A) (c : AuxStruct245 D β cd) (E : AuxNs79 D M w z Δ) (o : Option (Fin r)) :
    D.aux_sym_8435 fun x => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x) :=
  of_complex_option_lem_4 ((aux_decl_241 D).mul_mem ((aux_decl_241 D).algebraMap_mem lam) ((aux_decl_241 D).pow_mem (c.of_complex_lem_598 fun j => (of_complex_lem_505 E A j).1.1) w)) (fun i => (E.aux_sym_4243 i).1.1) o
theorem eq_of_derivation_complex_lem_10 {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} {y} {ξ : Fin (aux_decl_190 D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = aux_decl_266 D (β a) (s · j) y) :
    aux_sym_197 (s y) (fun j a => ξ a (s y j)) = aux_decl_357 D β s y := congrArg (aux_sym_197 _) (funext₂ fun j a => h a j)
theorem aux_lem_15705 {cd h_step_32550 A A' q q' π J} (aux_sym_3501 : derivationDef_32) (c : AuxStruct245 D β cd) (c' : AuxStruct245 D' β' h_step_32550) (E : AuxNs79 D M w z Δ) (E' : AuxNs79 D' M' w' z' Δ)
    (pt : AuxNs5672 (aux_decl_190 D) c₃) (cl : AuxNs2220 (aux_decl_190 D) c₄) (rk : aux_sym_9784 h_step_17870) (l : MvpolyComplexOptionStruct D w z (fun y => lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w) Q B A q d)
    (l' : MvpolyComplexOptionStruct D' w' z' (fun y => h_step_53604 * aux_decl_357 D' β' (aux_sym_10768 z' A') y ^ w') Q' B A' q' d') (aux_sym_3308 : M * L ∣ M'') (aux_sym_9284 : 0 < Q₂)
    (aux_sym_638 : ∀ a y, D'.AuxStruct153 M'' (w' * w) a → AuxNs2107 D'.X (fun x (o : Option _) => o.elim (a x) (aux_sym_10768 z' A' x)) y → ∀ f, f = a y / aux_sym_10768 z' A' y 0 ^ w →
      IsIntegral (aux_decl_203 (aux_sym_10778 (aux_sym_10768 z' A' y))) f → aux_sym_9152 Q₂ (aux_sym_10778 (aux_sym_10768 z' A' y)) f ∧ aux_sym_8743 w f (aux_sym_10778 (aux_sym_10768 z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (aux_decl_190 D * w)) (x1 : aux_sym_2118 a₁ μ) (aux_sym_9368 : aux_sym_2118 a₂ ((Q + Q' + (Q₂ + 2) ^ h_step_17870 + 2) ^ (c₃ * w)))
    (T : aux_sym_1065 D D' β β' π J L) (co : AuxNs1361 D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    AuxNs188 D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (h_step_53604 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := of_complex_lem_505 E A
  have hs' := fun j => (of_complex_lem_505 E' A' j).1.1
  have hG := of_complex_option_lem_15 lam A c E
  have hG' := of_complex_option_lem_15 h_step_53604 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, aux_sym_1254, aux_sym_9805, aux_sym_6360⟩ := l
  obtain ⟨h_step_42966, ⟨-, a', aux_sym_4711⟩, h_step_31025, -, h_step_6235⟩ := l'
  have u : ∀ x j, aux_sym_10768 z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, aux_sym_10768 z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize aux_sym_10768 z A = s at *
  generalize aux_sym_10768 z' A' = s' at *
  have hs := of_complex_lem_818 (s := fun x => s (π x)) (fun j => T.aux_sym_5811.2.2 _ (fs j).1.1) hs'
  have aux_sym_1305 := of_complex_lem_757 ((μ * d) ^ (k + 1) * d' ^ w) (of_complex_lem_757 (h_step_53604 ^ w / lam ^ (k + 1)) (aux_sym_7250 (aux_lem_14267 (T.aux_sym_4243 _ _ _ (E.aux_sym_4243 i)) aux_sym_3308) (k + 1)))
  have f1 := fun j => aux_lem_14267 (of_complex_lem_757 (h_step_53604 ^ w / lam ^ (k + 1)) (aux_lem_6664 (aux_sym_7250 (T.aux_sym_4243 _ _ _ (fs 0)) k) (T.aux_sym_4243 _ _ _ (fs j)))) aux_sym_3308
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.aux_sym_8435 fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (aux_decl_241 D').mul_mem (T.aux_sym_5811.2.2 _ (E.aux_sym_4243 _).1.1) (E'.aux_sym_4243 _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, aux_sym_5719⟩, aux_sym_3314, v6⟩ := (((aux_lem_14646 fun o => T.aux_sym_5811.2.2 _ (hG o)).aux_decl_400 (aux_lem_14646 hG')).aux_decl_400
    (((aux_lem_14646 (of_complex_option_lem_4 aux_sym_1305.1.1 hs')).aux_decl_400 (of_complex_lem_348 fun j => of_complex_option_lem_4 (f1 j).1.1 hs')).aux_decl_400 ((aux_lem_14646 hs).aux_decl_400 (aux_lem_14646 hp)))).ex c'
  have m := v2.1
  obtain ⟨aux_sym_6713, s0, q0, aux_sym_6360⟩ := aux_sym_6360 _ (aux_lem_20602 T.on v1)
  obtain ⟨h_step_34184, h_step_51066, -, h_step_6235⟩ := h_step_6235 _ v2
  choose ξ hξ using aux_sym_1508 aux_sym_3501 c' hs aux_sym_3314
  have aux_sym_8407 := (eq_of_derivation_complex_lem_10 (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have aux_sym_6691 := eq_of_derivation_complex_lem_10 (s := s') fun a j => hξ a (.inr j)
  have aux_sym_5404 := aux_lem_32614 aux_sym_1254 (T.on.1 m) s0
  have aux_sym_9087 := aux_lem_32614 h_step_31025 m h_step_51066
  have aux_sym_7089 := fun j f u v => (aux_sym_638 _ y (f1 j) (aux_sym_5719 j) f u v).1
  have aux_sym_4226 := fun v => (aux_sym_638 _ y aux_sym_1305 v3 _ rfl v).2
  have := aux_lem_11453 h pt cl rk a a' (u (π y)) (u' y) s0 h_step_51066 ξ (T.aux_sym_5811.1 y m) aux_sym_6713 h_step_34184 aux_sym_8407 aux_sym_6691 (co.2 y m (aux_subset_lem_34 v6)) (fun i => (h_step_6235 i).1) q0 aux_sym_9805
    (aux_sym_6360 i).2 ⟨d0.1, d0.2.1⟩ ⟨h_step_42966.1, h_step_42966.2.1⟩ aux_sym_5404 aux_sym_9087 aux_sym_9284 aux_sym_7089 hμ x1 aux_sym_9368 rfl aux_sym_4226
  simpa only [mul_one] using (MvpolyPolyNs67.aux_lem_9000 _ _ _ _ _ B _ 1 _ _ z' one_pos (of_option_lem_45 v3 this)).1 aux_sym_4711
def aux_sym_8407 (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def aux_sym_6691 (c₂ c₃ h_step_17870 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + h_step_17870 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def aux_sym_5404 (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem aux_sym_1290 (h : aux_sym_2064 D M w z β lam Q B) (l : Q' ≤ Q) : aux_sym_2064 D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem aux_sym_8482 (aux_sym_2103 : complexDef_243) (aux_sym_3501 : derivationDef_32) (cl : aux_sym_10278.complexExpDef_21) (aux_sym_6030 : complexOptionDef_14) (pt : ∀ e, ∃ c, AuxNs5672 e c) (aux_sym_4565 : auxDef_3254) : auxDef_9567 := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨h_step_17870, rk⟩ := aux_sym_7376.aux_lem_9958 2
  obtain ⟨c₁, aux_sym_4565⟩ := aux_sym_4565 n
  obtain ⟨c₂, aux_sym_638⟩ := aux_sym_6030 n
  obtain ⟨c, hc⟩ := aux_sym_4795 (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |aux_sym_5404 (aux_sym_8407 e ((x + 2) ^ c₁ + x)) (aux_sym_6691 c₂ (c₃ e) h_step_17870 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show aux_sym_360 _ by
    simp only [aux_sym_8407, aux_sym_6691, aux_sym_5404]
    with_reducible_and_instances repeat' first | exact aux_sym_360.aux_decl_6 | exact aux_sym_360.const _ | apply aux_sym_360.add | apply aux_sym_360.mul | apply aux_sym_360.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B L ν hn hn' hM hM' aux_sym_9577 h_step_43083 h_step_5294 E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (aux_decl_190 D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := aux_sym_4565 D r M w z Δ hn hM E β lam B aux_sym_9577 (aux_sym_1290 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := aux_sym_4565 D' r' M' w' z' Δ hn' hM' E' β' h_step_53604 B aux_sym_9577 (aux_sym_1290 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex aux_sym_2103 la.1
  obtain ⟨h_step_32550, k'⟩ := ex aux_sym_2103 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have aux_sym_838 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨aux_sym_2778, y2, h_step_28263⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have aux_sym_9215 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_step_20990 : aux_sym_2118 Y (L * ν) := ⟨p0.trans h_step_28263, p1.trans_le (Real.exp_le_exp.2 h_step_28263)⟩
  have h_step_31393 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans aux_sym_2778) (l'.d0.2.2.trans aux_sym_2778))
  have aux_sym_9856 := aux_sym_9215 (le_self_add.trans E.pos.2.2.2.2)
  have h_step_17866 := aux_sym_9215 (le_self_add.trans E'.pos.2.2.2.2)
  have h_step_34923 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left aux_sym_9856 a.cast_nonneg)
  have x1 : aux_sym_2118 (aux_sym_8407 (aux_decl_190 D) Y) _ := ((h_step_20990.le (Nat.le_mul_of_pos_left ν h_step_43083)).mul ((aux_sym_2118.aux_sym_111 h_step_31393).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (aux_sym_9215 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_step_34923 _)
  have aux_sym_9368 : aux_sym_2118 (aux_sym_6691 c₂ (c₃ (aux_decl_190 D)) h_step_17870 Y) _ := ((aux_sym_2118.aux_decl_157 h_step_31393).add (((((aux_sym_2118.aux_decl_157 y2).add ((aux_sym_2118.aux_decl_157 (aux_sym_9215 hM')).mul ((aux_sym_2118.aux_decl_157 (aux_sym_9215 hM)).mul
    (h_step_20990.le (Nat.le_mul_of_pos_right L h_step_5294))))).add (.aux_decl_157 aux_sym_9856)).aux_sym_105.pow le_rfl).aux_sym_105.pow le_rfl)).aux_sym_105.pow (h_step_34923 _)
  have aux_sym_7014 := x1.1
  have aux_sym_619 := aux_sym_9368.1
  have aux_sym_2634 := h_step_20990.1
  have aux_sym_6603 := abs_nonneg (c₄ (aux_decl_190 D))
  refine ⟨_, ?_, aux_sym_3091.mono (aux_sym_3091.mul (aux_sym_3091.pow (aux_sym_3091.mul x1.aux_decl_106 l.d0.2.1) w') (aux_sym_3091.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    aux_lem_11839 (aux_lem_15705 aux_sym_3501 k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (aux_sym_638 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_step_43083)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 aux_sym_9368 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_step_5294 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_step_17866 (by linarith) (by linarith) aux_sym_2634) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634)).trans
      ((le_add_of_nonneg_right (mul_nonneg aux_sym_6603 aux_sym_2634)).trans (le_add_of_nonneg_right (mul_nonneg aux_sym_2634 aux_sym_2634)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_step_17866 (by linarith) (by linarith) aux_sym_2634) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634))
      (mul_le_mul (le_abs_self _) aux_sym_9856 w.cast_nonneg aux_sym_6603)) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634)

end aux_sym_6671.aux_sym_7188.H.X

module
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberField222
public import Proofs.Measure.MeasureGaloisNumberFieldLe198
public import Proofs.Measure.MeasureGaloisNumberFieldLe283
public import Proofs.Galois.GaloisNumberFieldFinrankLt
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs60
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_lem_319 (hω : w.AuxStruct101 sc.ω) (h_step_14040 : w.aux_sym_9065 ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.aux_sym_49 x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.aux_sym_49 x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (aux_sym_7719 : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.AuxNs6603 ε fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he0 := sc.aux_sym_1729
  have hG : 100 ≤ sc.G := hT.trans h_step_41943
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have h_step_16681 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have h_step_29987 := MeasureGaloisNs28.aux_le_lem_8075 (d := (Fintype.card w.D : ℝ)) (cl := w.aux_sym_9065) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) h_step_16681 hB' sc.fld_1990
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.aux_sym_9065 * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_sqrt_le_lem_4 hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have aux_sym_9572 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have aux_sym_10464 : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem aux_lem_22909 {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) : ∀ τ, AuxNs5949 m (a τ) := by
  obtain ⟨-, -, g, -, -, h_step_23016⟩ := ha
  exact fun τ => (h_step_23016 τ).1

theorem of_zmod_lem_208 {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V : Unit → aux_sym_1797 → 𝓞 L} (h : w.algHomZmodDef_5 P n (sc.τ / 4) E V) : w.algHomZmodDef_5 P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.aux_sym_3445])⟩

open Classical in
theorem dist_le_lem_120 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (ha' : AuxNs5212 w sc c B m a') (aux_sym_9233 : AuxNs5212 w sc c B m (a + a')) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : dist (R.aux_sym_3555 (a + a') q X) (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q X) ≤ 15 * sc.e := by
  obtain ⟨h_step_14040, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨-, -, M0⟩ := MeasureGaloisNs173.alg_hom_lem_168 R aux_sym_9233 hq hX
  obtain ⟨hy0, -, aux_sym_1090⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  obtain ⟨h_step_2737, -, M2⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha' hq hX
  rw [hn] at M0 aux_sym_1090 M2
  obtain ⟨hA, hC⟩ := MeasureGaloisNs187.dist_le_lem_150 sc hIn h_step_14040 hy0 h_step_2737 (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω M0 aux_sym_1090) M2) hC
  have h_step_2030 : sc.ω.AuxNs6603 (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X)) (w.aux_sym_27 P (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q X)) ≤ 5 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc aux_sym_9233 hq hX P hP
    have h_step_42058 := of_zmod_lem_208 (sc := sc) hE
    have e0 : dist (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X))
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E h_step_42058
    have e1 : dist (w.aux_sym_27 P (R.aux_sym_3555 a q X))
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ≤ sc.e := d1 E h_step_42058
    have e2 : dist (w.aux_sym_27 P (R.aux_sym_3555 a' q X))
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a' p.2) (E p)) ≤ sc.e := d2 E h_step_42058
    have hCA := MeasureGaloisNs223.alg_hom_finset_of_zmod_lem_2 (w := w) P (aux_lem_22909 ha) (aux_lem_22909 ha') E (by convert hE.1)
    replace e0 : dist (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X))
        ((aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ⊞₂
          (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X))) hCA.symm).trans_le e0
    have h_step_46467 := dist_lem_19 (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_27 P (R.aux_sym_3555 a' q X))
      (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p))
      (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a' p.2) (E p))
    have t1 := dist_triangle (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X))
      ((aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ⊞₂
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a' p.2) (E p)))
      (w.aux_sym_27 P (R.aux_sym_3555 a q X) ⊞₂ w.aux_sym_27 P (R.aux_sym_3555 a' q X))
    have t2 := dist_triangle (w.aux_sym_27 P (R.aux_sym_3555 (a + a') q X)) (w.aux_sym_27 P (R.aux_sym_3555 a q X) ⊞₂ w.aux_sym_27 P (R.aux_sym_3555 a' q X))
      (w.aux_sym_27 P (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q X))
    rw [dist_comm] at h_step_46467 d3
    linarith
  have := dist_le_lem_319 hIn h_step_14040 (R.approx X aux_sym_9233 hq hX) hA le_rfl le_rfl le_rfl (by linarith) h_step_2030
  linarith

open Classical in
theorem dist_le_of_nnreal_lem_29 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (h_step_21035 : AuxNs5212 w sc c B m (κ • a)) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : dist (R.aux_sym_3555 (κ • a) q X) (κ • R.aux_sym_3555 a q X) ≤ 12 * sc.e := by
  obtain ⟨h_step_14040, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨-, -, M0⟩ := MeasureGaloisNs173.alg_hom_lem_168 R h_step_21035 hq hX
  obtain ⟨-, -, aux_sym_1090⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  rw [hn] at M0 aux_sym_1090
  have hT := sc.aux_sym_5686
  have he0 := sc.aux_sym_1729
  have hG : 100 ≤ sc.G := hT.trans sc.aux_sym_10381
  have hA := aux_sym_9833.Field.AuxNs305.AuxNs1686.of_nnreal_lem_461 w (R.approx X ha hq hX) hκ (by linarith)
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω M0 aux_sym_1090
  have h_step_2030 : sc.ω.AuxNs6603 (1 / 10 + 1 / 10) fun P =>
      dist (w.aux_sym_27 P (R.aux_sym_3555 (κ • a) q X)) (w.aux_sym_27 P (κ • R.aux_sym_3555 a q X)) ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
    have h_step_42058 := of_zmod_lem_208 (sc := sc) hE
    have e0 : dist (w.aux_sym_27 P (R.aux_sym_3555 (κ • a) q X))
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E h_step_42058
    have e1 : dist (w.aux_sym_27 P (R.aux_sym_3555 a q X))
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ≤ sc.e := d1 E h_step_42058
    have hCS := MeasureGaloisNs28.alg_hom_finset_of_zmod_lem_3 w P (aux_lem_22909 ha) κ E (by convert hE.1)
    replace e0 : dist (w.aux_sym_27 P (R.aux_sym_3555 (κ • a) q X))
        (κ • aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.aux_sym_27 P (R.aux_sym_3555 (κ • a) q X))) hCS.symm).trans_le e0
    rw [aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_925]
    have h_step_44587 : dist (κ • w.aux_sym_27 P (R.aux_sym_3555 a q X))
        (κ • aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le h_step_44587)).trans (by linarith))
  have h_step_39840 : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have h_step_16681 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.aux_sym_2272.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := dist_le_lem_319 hIn h_step_14040 (R.approx X h_step_21035 hq hX) hA (by linarith) h_step_16681 h_step_39840 (by norm_num) h_step_2030
  linarith

theorem dist_sum_le_of_finset_lem_5 {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → aux_sym_4209 L} (hc : 1 ≤ c)
    (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (aux_sym_11019 : ∀ s : Finset ν, AuxNs5212 w sc c B m (∑ i ∈ s, a i))
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (l : List ν) (hl : l.Nodup) :
    dist (R.aux_sym_3555 (l.map a).sum q X) ((l.map fun i => R.aux_sym_3555 (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : AuxNs5212 w sc c B m (l.map a).sum := by
      have h := aux_sym_11019 l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : AuxNs5212 w sc c B m (a i + (l.map a).sum) := by
      have h := aux_sym_11019 (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := dist_le_lem_120 R hc (ha i) hS hiS hq hX
    have h2 := dist_lem_19 (R.aux_sym_3555 (a i) q X) (R.aux_sym_3555 (l.map a).sum q X) (R.aux_sym_3555 (a i) q X)
      ((l.map fun i => R.aux_sym_3555 (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.aux_sym_3555 (a i + (l.map a).sum) q X) (R.aux_sym_3555 (a i) q X ⊞₂ R.aux_sym_3555 (l.map a).sum q X)
      (R.aux_sym_3555 (a i) q X ⊞₂ (l.map fun i => R.aux_sym_3555 (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem dist_le_lem_327 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a')
    (aux_sym_9233 : AuxNs5212 w sc c B m (a + a')) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (a + a') q X) (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := dist_le_lem_120 R hc ha ha' aux_sym_9233 hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have aux_sym_10464 : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_le_lem_2 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (h_step_21035 : AuxNs5212 w sc c B m (κ • a)) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (κ • a) q X) (κ • R.aux_sym_3555 a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := dist_le_of_nnreal_lem_29 R hκ hc ha h_step_21035 hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have aux_sym_10464 : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_finset_le_of_card_lem_4 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → aux_sym_4209 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (hs : AuxNs5212 w sc c B m (∑ i, a i))
    (aux_sym_11019 : ∀ s : Finset ν, AuxNs5212 w sc c B m (∑ i ∈ s, a i))
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (∑ i, a i) q X) (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := dist_sum_le_of_finset_lem_5 R hc ha aux_sym_11019 hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.aux_sym_3555 (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end aux_sym_10207.AuxNs205.MeasureGaloisNs60

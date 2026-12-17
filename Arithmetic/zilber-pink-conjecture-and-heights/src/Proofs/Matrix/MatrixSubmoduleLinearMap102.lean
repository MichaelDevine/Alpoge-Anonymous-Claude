import Proofs.Matrix.MatrixDetSubmodule47

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_4504 aux_sym_4504.K aux_sym_4504.A Complex
open aux_sym_6671.LT.A hiding aux_decl_38 aux_eq_lem_8533 aux_eq_lem_12289 aux_lem_29068 
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79 aux_sym_10430 auxDef_12172)
open aux_sym_4729.aux_sym_5566 (aux_lem_30349 aux_le_lem_8838 aux_le_lem_8572 matrix_le_of_complex_lem_2 det_complex_le_lem sum_ne_zero_lem_18 prime_ne_zero_lem_5 aux_lem_27121 of_matrix_complex_lem_36 of_finset_lem_393)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_4369 (w : auxDef_6781) : aux_sym_4729.aux_sym_5566.aux_sym_8546 (aux_sym_4729.aux_sym_5566.aux_sym_4191 · 32) aux_sym_3121 rfl := fun D C g aux_sym_10991 R₀ h_step_11366 => by
  have hT := aux_lem_30349 h_step_11366.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (AuxNs1334 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.aux_lem_361 a'.1 hb a.2 a'.2
  have aux_sym_8753 : ∀ (t : Fin g.l → _) Q (σ : aux_sym_5908), (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → AuxNs1334 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := matrix_le_of_complex_lem_2 w (fun (t : Fin g.l → _) Q => AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    aux_lem_27121 h_step_11366.aux_decl_53 h_step_11366.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := matrix_le_of_complex_lem_2 w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ AuxStruct245 g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => of_matrix_complex_lem_36 h_step_11366.2.2.1 hT.1 a.1 (aux_lem_27121 h_step_11366.aux_decl_53 h_step_11366.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 31, -, h₃⟩ := aux_sym_4729.aux_sym_5566.aux_sym_7138 w D C g aux_sym_10991 R₀ h_step_11366
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_11366
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : AuxStruct23 e := ⟨w, aux_lem_18882 D C e.toAuxStruct292, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874
  obtain ⟨a, ha, x, E, on⟩ := e.fld_1150.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.aux_sym_1319 aux_lem_11731 ((aux_iff_lem_1748 (s := e.toAuxStruct242)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.aux_decl_349
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : aux_sym_4323 e (Q * P') = g * E := by rw [aux_sym_561, p2, show aux_sym_4323 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (aux_sym_8753 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := aux_sym_10.aux_lem_3476 (aux_sym_5889 e.hH.1).1.toAuxStruct77 g1
  have hE : E = g' * aux_sym_4323 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 aux_sym_8753
  generalize Q * P' = F at *
  obtain ⟨V, aux_sym_5312⟩ := q.aux_sym_5312
  obtain ⟨dl, ν', u', aux_sym_1464, mu⟩ := s.aux_sym_255 f q aux_sym_5312
  refine ⟨⟨aux_iff_lem_1748.2 f, aux_lem_22595 ?_, fun a m => s.d.mem_of_matrix_complex_lem_3 q (M.aux_sym_3800 (aux_sym_7515 m))⟩, ⟨P * S, aux_lem_22595 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν aux_sym_2926 => ?_⟩
  · rw [Matrix.map_mul, s.aux_sym_178.1] at sF
    rw [← Matrix.mul_one (aux_sym_4323 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => aux_eq_lem_7040 _ _
  · rw [aux_sym_561, aux_sym_561, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (aux_sym_7538 e.toLoc)) (map_one (aux_sym_7538 e.toLoc))).symm
  · have c := cd.aux_sym_4629 s.d.aux_decl_389 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [aux_sym_561, aux_sym_561, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (aux_sym_7538 e.toLoc) * aux_sym_4323 e F)
    generalize e.P₀ * S.map (aux_sym_7538 e.toLoc) = T at *
    have k : ∀ d β, aux_sym_10430 D D d β → T * aux_sym_4323 e F * aux_decl_38 β * (T * aux_sym_4323 e F) = T * aux_sym_4323 e F * aux_decl_38 β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (eq_zero_of_complex_lem_74 hk ((f.ker ((T * aux_sym_4323 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have aux_sym_5336 := k _ _ (aux_lem_3587 one_pos)
    have aux_sym_5555 := k _ _ hk
    have aux_sym_3657 := k _ _ (aux_lem_33225 hk)
    rw [aux_eq_lem_8533, mul_one] at aux_sym_5336
    generalize T * aux_sym_4323 e F = π at *
    have := AuxStruct245.aux_sym_256 (det_ne_zero_lem_7 D.mem) (fun y => (c.aux_sym_4629 (aux_lem_1208 hk) (aux_eq_lem_4216 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) aux_decl_38 α * π * aux_eq_lem_10626 hk * π * aux_decl_38 α⁻¹ + aux_decl_38 α * aux_sym_5336 * aux_decl_38 α⁻¹ - aux_decl_38 α * aux_sym_3657 - aux_sym_5555 * aux_decl_38 α⁻¹ - π * aux_eq_lem_4216 hk + aux_sym_5336)
    change aux_decl_38 α * π = π * aux_decl_38 α
    linear_combination (norm := noncomm_ring) this * aux_decl_38 α - aux_decl_38 α * π * aux_eq_lem_10626 hk
  · obtain ⟨g₂, aux_sym_1112, rfl⟩ := e.fld_1150.aux_sym_9570 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem aux_sym_1112 g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.aux_sym_92 hk t.2.1
    have aux_sym_2926 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; aux_sym_5312.aux_decl_262 a ν ▸ s.aux_sym_2926 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin aux_sym_5312 s.d.un aux_sym_1464 mu aux_sym_2926
    exact ⟨s.aux_sym_90 dg t (M.aux_lem_5686 ▸ m) z, _, t', t1, aux_sym_2926, t2⟩
  · obtain ⟨h_step_20693, rfl, z, y, co, z'⟩ := q.lift aux_sym_5312 ν
    have m := (s.d.aux_sym_1814 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.aux_sym_9828.aux_sym_7026 _ (M.aux_lem_5686 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.aux_sym_9299 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← complex_eq_lem_416, s.d.aux_decl_389.aux_decl_130 s.d.r _ _, s.d.aux_sym_326, aux_sym_422 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.aux_sym_92 hk t.2.1
    obtain rfl : ν = h_step_20693 := aux_eq_lem_12124 s.d.σ fun j => (s.val dg t m (by rw [s.d.aux_sym_326, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin aux_sym_5312 s.d.un aux_sym_1464 mu aux_sym_2926
    refine ⟨τ, t', t1, ⟨_, t, s.aux_decl_212 dg hk fun j => ?_, M.aux_lem_5686 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (aux_sym_4323 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => aux_sym_5312.aux_decl_262 a ν ▸ aux_sym_2926 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.aux_sym_9299 x, ← complex_eq_lem_416, ← s.d.aux_decl_389, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.aux_sym_9299, (f.ker x).2 a]), neg_zero, mulVec_zero]
end aux_sym_6671.aux_sym_6390.aux_sym_8820
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_4504 aux_sym_4504.K aux_sym_4504.A Complex IsLocalRing Filter
open aux_sym_6671.LT.A hiding aux_decl_38 aux_eq_lem_8533 aux_eq_lem_12289 aux_lem_29068 
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79 aux_sym_10430 auxDef_12172)
open aux_sym_4729.aux_sym_5566 (aux_lem_30349 aux_le_lem_8838 aux_le_lem_8572 matrix_le_of_complex_lem_2 det_complex_le_lem sum_ne_zero_lem_18 prime_ne_zero_lem_5 aux_lem_27121 of_matrix_complex_lem_36 of_finset_lem_393)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_lem_29985 (w : auxDef_6781) : aux_sym_4729.aux_sym_5566.aux_sym_8546 (aux_sym_4729.aux_sym_5566.aux_sym_4191 · 33) aux_sym_8900 rfl := fun D C g aux_sym_10991 R₀ h_step_11366 => by
  have hT := aux_lem_30349 h_step_11366.1
  have aux_sym_8840 := AuxNs4163.aux_lem_27561 w
  have aux_sym_8905 := AuxNs4163.aux_lem_6958 aux_decl_67
  have aux_sym_3644 := aux_sym_8820.aux_sym_10991
  have rk := aux_lem_7153 aux_decl_67
  classical
  have d := aux_lem_18882 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.aux_lem_22895 f
  choose h hh using fun o => aux_exists_lem_4 d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := matrix_le_of_complex_lem_2 w (fun (J : Finset _) π => AuxStruct245 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ aux_sym_8738 i = if i ∈ J then aux_sym_8738 i else 0)
    fun J π a => of_finset_lem_393 h_step_11366.aux_decl_53 hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 31, -, h₂⟩ := aux_sym_4729.aux_sym_5566.aux_sym_7138 w D C g aux_sym_10991 R₀ h_step_11366
  obtain ⟨c₃, _ : c₃ ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 32, -, h₃⟩ := aux_sym_4729.aux_sym_5566.aux_sym_2804 w D C g aux_sym_10991 R₀ h_step_11366
  obtain ⟨ν₁, c₄, _, h₄⟩ := prime_ne_zero_lem_5 h_step_11366.2.2.1 hT.1 d.σ hc
  obtain ⟨h_step_17870, _, -, h₅, -⟩ := aux_le_lem_8838 d.σ h_step_11366.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_11366
  refine And.right (a := True) ⟨trivial, fun p _ e u l F aux_sym_4369 i f aux_sym_4243 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : AuxStruct196 e := h₃ p e u (by omega)
  subst u
  have t : AuxStruct23 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (aux_eq_zero_lem_548 w e.toLoc)
  have fr := (aux_iff_lem_1748 (s := e.toAuxStruct242)).1 aux_sym_4369.fr.1
  have q := d.aux_lem_31087 fr aux_sym_4369.fr.2.2
  obtain ⟨V, aux_sym_5312⟩ := q.aux_sym_5312
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.aux_sym_4381 a₀ f
  obtain ⟨s, r, aux_sym_1211, aux_sym_6407⟩ := d.aux_sym_1032 (fun o f => (aux_sym_3644 D _ _ _ _ aux_sym_10991 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, aux_sym_6833⟩, W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3644 D _ _ _ _ aux_sym_10991 d k f₀
  obtain ⟨k₁, r₁⟩ := d.aux_exists_lem_231 σ₁ k
  have f₁ := (d.sj σ₁).aux_ne_zero_lem_383 r₁ f₀
  obtain ⟨T, aux_sym_10299, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => aux_sym_6833 (by rw [d.aux_eq_lem_13480 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (aux_sym_6407 a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 u (d.aux_lem_12147 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.aux_lem_29957 u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_step_31248, h_step_20213, h_step_40393⟩ := aux_sym_3763 (aux_sym_5284 e.hH.1) (W := W.map (aux_sym_4323 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.aux_sym_625 x
    exact ⟨_, aux_sym_3055 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ aux_sym_8738 j = aux_sym_8738 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_step_20213 _ (h_step_31248 (aux_sym_8738 j))
    conv_lhs at b => rw [cd.aux_sym_139 e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.aux_sym_139 e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have aux_sym_9551 : ∀ j a, aux_sym_7538 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (aux_sym_7538 e.toLoc) *ᵥ aux_sym_8738 j) a := fun j a => by simp
  have aux_sym_3081 : aux_sym_6941 e.H π i := ⟨aux_lem_22595 ((aux_sym_561 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_step_20213 _ (h_step_31248 x)))),
    fun y => aux_lem_22595 (by
      rw [aux_sym_561, aux_sym_561, show aux_sym_4323 e (ad e.H.L e.W y) = ad e.H.L ℂ (aux_sym_7538 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show aux_sym_7538 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => aux_lem_11062 e.toLoc (by
        rw [aux_sym_9551, h_step_20213 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, aux_sym_2416, (mulVec_mulVec _ _ _).trans (q.aux_sym_139 a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_step_10285, aux_sym_7014, aux_sym_619⟩ := (aux_sym_8840.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, aux_sym_8248⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using ne_zero_of_prime_lem_17 e.v.hp.1 (aux_eq_zero_lem_548 w e.toLoc) two_ne_zero (by omega))
  have aux_sym_3459 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.ringHomDef_149 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← aux_sym_8248]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.ringHomDef_149 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [aux_sym_8248, map_ofNat]))))⟩
  obtain ⟨y, aux_sym_4298, g, g1, ζ, ε, aux_sym_2778, y2, e1, e2⟩ := t.aux_sym_357 r aux_sym_6407 aux_sym_1211 aux_sym_8840 (by omega) (fun o u => (h₅ (r.aux_sym_3150 o (r.aux_sym_638 o u))).trans_lt (by omega))
    (fun o => if o = k then h_step_10285 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using aux_sym_7014, fun z => ((aux_sym_619 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : aux_sym_8367 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [aux_sym_8367, (r.aux_sym_3150 o (r.aux_sym_638 o u)).aux_sym_191, Finset.sum_empty]; module
      exact ⟨by simpa using (aux_sym_3459 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.aux_sym_638 o u)) (by
        rw [← z, (aux_sym_3459 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, -⟩ := t.aux_sym_5344 r aux_sym_6407 aux_sym_1211 hT nm (h_step_20693 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (aux_sym_6407 a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.aux_decl_262 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.aux_sym_3150 o (r.aux_sym_638 o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.aux_sym_3150 o (r.aux_sym_638 o v)).aux_sym_191, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [aux_sym_8248, map_ofNat])
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_decl_321 w e.toLoc r aux_sym_1211 (by omega) h₄ (ε := ε) (ζ := ζ) aux_sym_6691 (fun v => ((aux_iff_lem_148 w e.toLoc).2 (aux_sym_5404 v)).trans (aux_sym_3459 _).1) aux_sym_9087 aux_sym_619
    (fun o u b => by simpa [b, (aux_sym_3459 _).1] using e1 o u) (by simpa using e1 k aux_sym_1211)
  have γ := (aux_sym_5889 d.σ).1
  obtain ⟨g', g2, gg⟩ := aux_sym_10.aux_lem_11867 γ.toAuxStruct77 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, aux_sym_3505 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    aux_sym_2393 fun i a _ _ c => aux_mem_lem_2281 a (AddSubgroup.mem_top _) c
  have lm := d.aux_decl_389.mul (aux_iff_lem_1783.2 (γ.aux_lem_22736 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := aux_sym_10.aux_eq_lem_16063 d.r gg
  have h_step_16599 := mul_eq_one_comm.1 pp
  have aux_sym_5026 := fun σ => aux_sym_138 r lm pp (fun o => Units.map (aux_sym_7538 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = aux_sym_4323 e (aux_sym_2003 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [complex_eq_lem_746, aux_sym_2003]; simp only [map_prod, map_zpow, prod_eq_of_finset_lem_25]] at aux_sym_5026
  have ra' : ∀ σ : aux_sym_5908, (e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← aux_sym_10.aux_sym_1641, aux_sym_561, ← mul_assoc (_ * g), mul_assoc _ g, ← (aux_sym_7089 g g1).eq, ← mul_assoc e.P₀, ← aux_sym_8407, mul_assoc (aux_decl_38 θ₁), mul_assoc (aux_decl_38 θ₁),
      mul_assoc (aux_decl_38 θ₁), Matrix.map_mul, aux_sym_5026, show (aux_decl_38 θ₁).map σ = aux_decl_38 θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.aux_sym_6188 (A := e.w.V.toSubring) (aux_mem_lem_902 e.toLoc)
  have aux_sym_4725 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (aux_sym_8248 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    aux_lem_5108 (aux_lem_5108 (aux_lem_5108 c.1 (aux_mem_lem_2079 aux_sym_4725 (le g1))) fun _ _ => aux_mem_lem_902 e.toLoc _) (aux_lem_5108 (aux_mem_lem_2079 aux_sym_4725 (le g2)) c.2)
  obtain ⟨θ', t1, t2, aux_sym_9222⟩ := aux_sym_8905 D p e.w _ _ y aux_sym_4298 e.v.hp.1 (aux_iff_lem_1783.1 ((lm.mul (aux_iff_lem_1783.2 (complex_eq_lem_746 e.H₀ u ▸ aux_sym_10.aux_lem_24200 _))).mul (lm.aux_decl_130 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_16599, one_mul, ← mul_assoc (aux_sym_4323 e _), ← aux_sym_561, aux_sym_10.aux_eq_lem_13438,
      show aux_sym_4323 e (1 : aux_sym_5046 D.n e.W) = 1 from map_one (aux_sym_7538 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [aux_sym_2778, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_step_16599, one_mulVec, ← mulVec_mulVec, complex_eq_lem_746,
      aux_eq_lem_11212 (d.aux_sym_741 (M.aux_sym_3800 e.aux_sym_7269.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, aux_sym_8244, aux_sym_10718⟩ := q.aux_sym_502 (aux_sym_2393 (fun i a b _ _ => aux_mem_lem_1901 a b (Subring.mem_top _)) g2)
  have aux_sym_1654 : g₀ * aux_sym_4323 e F = aux_sym_4323 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_10718, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have aux_sym_5955 : ∀ u, aux_sym_4323 e F * e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ u) = aux_sym_4323 e (aux_sym_2003 e.H fun k => aux_sym_78 u (V k)) * (aux_sym_4323 e F * e.P₀) := fun u => by
    rw [complex_eq_lem_746, complex_eq_lem_746, aux_sym_5312.aux_sym_2003]
    exact congrArg (aux_sym_2003 e.H · * _) (funext fun k => Units.ext (eq_of_ring_hom_lem_125 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.aux_lem_22895 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 aux_sym_5026 ra' en c aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_3459 hc hh
  refine ⟨T, θ', fun j => (aux_sym_78 u (e.H.wt j ᵥ* V)).1, π, y, ⟨aux_sym_4298, aux_lem_33201.2 fun φ => ?_⟩, g₀, aux_sym_8244, aux_sym_10299, aux_sym_3081, ⟨t2, aux_sym_9222, aux_iff_lem_1748.2 (fr.aux_sym_4629 ((aux_sym_5889 e.hH.1).1.aux_lem_22736 aux_sym_8244)
    (aux_iff_lem_1783.1 (lm.mul (d.aux_decl_389.aux_decl_130 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.aux_sym_4565, one_mul, pp]) (by simp only [aux_sym_2778, ← mulVec_mulVec]) aux_sym_1654), ?_,
      fun a b ne => ?_, fun a z => by simp [z, aux_sym_10.aux_eq_lem_6508], fun a => ?_⟩, ⟨i, aux_sym_3081, by simpa only [← aux_sym_5312 i k a₀] using aux_sym_7098⟩, fun ν₂ b aux_sym_6806 aux_sym_6682 => ?_⟩
  · convert aux_lem_3956.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [aux_sym_135]
  · rw [aux_sym_1654, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_16599, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_5955]
    simp only [aux_sym_2003, eq_of_matrix_lem_849, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', aux_sym_9368⟩ := q.row b
    simpa only [← aux_sym_5312 _ _ x1, ← aux_sym_5312 _ _ aux_sym_9368] using s2 a' b' fun z => ne (q.aux_eq_lem_5298 x1 aux_sym_9368 z)
  · obtain ⟨b, x1⟩ := e.hH.1.aux_mem_lem_2390 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, aux_eq_lem_4051, sub_vecMul, smul_vecMul, ← aux_sym_5312 i k a₀, ← dotProduct_mulVec, q.aux_sym_5928 aux_sym_5312 a₀ ci (r.aux_sym_3150 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, aux_eq_lem_14259, aux_sym_4243, mul_zero, sub_zero]
  obtain ⟨h_step_20693, rfl, x1, -⟩ := q.lift aux_sym_5312 ν₂
  obtain ⟨θ, v, v1, v2, v3, aux_sym_5719, -, aux_sym_3314, v6, h_step_35123⟩ := t.aux_sym_5344 r aux_sym_6407 aux_sym_1211 hT nm (h_step_20693 := h_step_20693) (fun a σ u => by
    have x0 := (aux_sym_5312.aux_decl_262 a₀ h_step_20693).trans aux_sym_6806.1
    rcases aux_sym_9490 σ with ⟨o, z, aux_sym_9368, aux_sym_9616⟩ | aux_sym_9368
    · obtain rfl := d.aux_eq_lem_5961 u (d.aux_lem_18319 aux_sym_9616) f₀
      exact aux_sym_9368.elim (fun aux_sym_9368 => aux_sym_9368 ▸ x0) fun aux_sym_9368 => by rw [aux_sym_10.aux_eq_lem_16109 aux_sym_9368, x0, neg_zero]
    by_cases! o : ∃ j, (aux_sym_4323 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (aux_sym_5312.aux_decl_262 o h_step_20693).trans (aux_sym_6806.2 j (funext fun b => aux_lem_11062 e.toLoc ((aux_sym_9551 j b).trans ((congrFun (h_step_40393 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, aux_sym_9616, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ aux_sym_8738 k)) z
      rw [aux_sym_9368 z aux_sym_9616, mulVec_zero, d.aux_eq_lem_13480 u f₀, mulVec_smul, mulVec_mulVec, q.aux_sym_139 o (q.aux_ne_zero_lem_383 o ((d.sj σ).aux_ne_zero_lem_383 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) aux_sym_6682
  refine ⟨θ, _, aux_sym_3795 (u := fun k => aux_sym_78 v (V k)) fun k => aux_lem_6610 v3 _, v1, ?_, fun a a' => ?_, aux_lem_29068 ?_, v6, h_step_35123⟩
  · rw [← Matrix.mul_one (_ * aux_decl_38 θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_decl_38 θ), v2, ← Matrix.mul_assoc, aux_sym_5955, aux_sym_561, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [aux_sym_2003, AuxNs4060.aux_sym_9569, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [eq_of_matrix_lem_849, dotProduct_mulVec]; exact aux_sym_5719 _, dvd_zero _]
  · have aux_sym_9368 : aux_decl_38 θ = e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have aux_sym_9616 : Commute (aux_sym_4323 e (aux_sym_2003 e.H₀ v)) (aux_sym_4323 e (aux_sym_2003 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← aux_sym_561, ← aux_sym_561, aux_sym_10.aux_sym_1641, aux_sym_10.aux_sym_1641, mul_comm]
    have aux_sym_647 := (((aux_sym_3314 g g1).mul_right aux_sym_9616).mul_right (aux_sym_3314 g' g2)).eq
    rw [aux_eq_lem_12289, aux_eq_lem_12289, t1, aux_sym_9368]
    linear_combination (norm := noncomm_ring) e.P₀ * aux_sym_647 * e.P₀⁻¹            + e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * d.aux_sym_4565 * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * aux_sym_4323 e (aux_sym_2003 e.H₀ u) * g' * d.aux_sym_4565 * aux_sym_4323 e (aux_sym_2003 e.H₀ v) * e.P₀⁻¹
end aux_sym_6671.aux_sym_6390.aux_sym_8820

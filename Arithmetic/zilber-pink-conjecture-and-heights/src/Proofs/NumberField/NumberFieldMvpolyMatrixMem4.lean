import Proofs.NumberField.NumberFieldMvpolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs195
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open Subring (inclusion)
open aux_sym_7961 (AuxNs199 aux_sym_10149)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M' R'} {a : AuxStruct121 v C s M} {b : AuxStruct121 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.AuxNs5052 H N) (P : W.AuxNs635 N v)
include A P

theorem aux_decl_367 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_6332 : complexDef_643) (aux_sym_1018 : ringHomDef_87) (aux_sym_7916 : ringHomDef_51) (h : AuxNs346 a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.auxDef_38 v M, ∃ η, aux_sym_9593 a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have aux_sym_8744 := localization_alg_hom_lem_4 aux_sym_3403 δ.aux_sym_8744 (a := r₀) fun u => n (by simpa using e.add (aux_sym_3308 ι u))
  set h_step_565 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (aux_sym_6332 _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ h_step_565 aux_sym_8744 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 aux_sym_8744.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P aux_sym_7045 aux_sym_1018 (push δ h_step_565 aux_sym_8744 x t)
  obtain ⟨η, e', -⟩ := lift aux_sym_7045 h a'.aux_sym_7045 (ι'.comp h_step_565)
  have c : ∀ q, η (ι q) = ι' (h_step_565 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ aux_sym_1466 η e
  refine ⟨a', aux_sym_208 h', η, aux_sym_1626 A P aux_sym_7916 h' h (h_step_565 := h_step_565) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    aux_lem_28265 a'.aux_sym_7045 ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (h_step_565 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (aux_sym_3308 ι (((aux_sym_3403 _ R _ δ.aux_sym_8744.1).2.2.2.1 _ h_step_565).2 p (localization_alg_hom_lem_6 r₀) δ.aux_sym_8744 aux_sym_8744 q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (aux_sym_1466 η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := aux_lem_28265 k u (dvd_sub_comm.1 (aux_sym_1466 f e))
    obtain ⟨f', e₁, h_step_20730⟩ := lift aux_sym_7045 h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', aux_sym_1952 aux_sym_7045 h k ?_, fun g u => h_step_20730 g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem ring_hom_iff_lem_4 (aux_sym_7045 : auxDef_13510) (aux_sym_4832 : coprimeDef_2) (new : ringHomDef_24) (aux_sym_1018 : ringHomDef_87) {φ : W.S j →+* R} {g} (aux_sym_4369 : φ.Etale) (is : AuxNs199 (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.aux_sym_3628 y (aux_sym_5049 v (x.comp φ))) : ∃ a ∈ W.auxDef_38 v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.aux_sym_7508 ξ y E ↔ W.aux_sym_3628 y ((aux_sym_5049 v (ξ.comp ψ)).comp φ) ∧ E = g.map (aux_sym_5049 v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ aux_sym_10149 (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, aux_sym_5370, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (aux_sym_4832 _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (aux_sym_1175 P (Nat.coprime_one_left p)).2 t aux_sym_4369 is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, aux_sym_5370.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P aux_sym_7045 aux_sym_1018 δ
  obtain ⟨z, rfl, -⟩ := on aux_sym_7045 P h t'
  refine ⟨a, aux_sym_208 h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (aux_sym_1466 ι e')⟩
  · exact (congrArg (fun z => W.aux_sym_9184 y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.aux_sym_9184 y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem aux_sym_36 (sat : auxDef_6004) (h : AuxNs346 a δ ι) {f} (co : AuxStruct9 a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, aux_sym_7098, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, aux_sym_4369, aux_sym_8653⟩ := a.aux_sym_4369
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.aux_mem_lem_1739 l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.aux_mem_lem_64
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((aux_sym_7098 f₀ fun _ => rfl).2 i f co l))
  have aux_sym_3055 := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.aux_sym_1398 _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have aux_sym_4542 := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at aux_sym_3055 aux_sym_4542
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * aux_sym_3055
  have aux_sym_8706 : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := aux_sym_8706 A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact aux_sym_8811 v (isUnit_of_dvd_unit (u y _ ((aux_sym_4421 h t).aux_sym_81 δ.aux_sym_8942.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.aux_sym_5205 δ.j
  let h₀ : W.S δ.j := ⟨_, A.aux_mem_lem_1720 δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => aux_sym_8706 _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.aux_sym_9409 (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) aux_sym_3055
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) aux_sym_4542) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have aux_sym_1850 : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine of_subring_lem_15 (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.aux_sym_4369 δ.j).1 aux_sym_4369 aux_sym_3055 (le aux_sym_4542) (fun q => Subring.mem_comap.1 (mem_of_subring_lem_27 A _ (fun b => Subring.mem_comap.2 (aux_sym_8706 b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, aux_sym_8653, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (aux_sym_1850 w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) aux_sym_3055) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact aux_sym_1850 _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem aux_sym_4542 mU) o
    · exact aux_sym_1850 (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem aux_sym_4542 _)) o
omit A P

theorem aux_decl_363 (conn : aux_sym_7961.auxDef_13077) (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_4832 : coprimeDef_2) (aux_sym_6332 : complexDef_643) (new : ringHomDef_24) (aux_sym_1018 : ringHomDef_87) (aux_sym_7916 : ringHomDef_51)
    (sat : auxDef_6004) : aux_sym_2246 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact aux_decl_367 A P aux_sym_3403 aux_sym_7045 aux_sym_6332 aux_sym_1018 aux_sym_7916 h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := ring_hom_iff_lem_4 A P aux_sym_7045 aux_sym_4832 new aux_sym_1018 h.aux_sym_4369.1 h.aux_sym_4369.2 (x := x) ((h.on _ _ _).1 t).1
    have aux_sym_4369 : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨aux_sym_4369 b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.aux_sym_4369 j).2.1 (aux_lem_27144 (A.aux_sym_4369 j).2.2.1 (ψ.comp φ)) _
      (aux_sym_7961.of_ring_hom_lem_91 h.aux_sym_4369.2.1 ψ)).1 _ (c b).2.1).unique (aux_lem_21788 (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : aux_sym_10607 g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((aux_sym_3403 _ _ _ (A.aux_sym_4369 j).1).2.2.2.1 _ φ).1.2 h.aux_sym_4369.1
    have := ((aux_sym_1508 _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [aux_sym_4369, a.dt] using this
  · haveI := of_complex_lem_802 v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (aux_eq_zero_lem_548 v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact aux_lem_21176.2 (k l)
    have n := A.aux_ne_zero_lem_1060 t.aux_sym_208 t.le
    have r : ∀ l, residue _ (ε ⟨_, A.aux_mem_lem_1739 l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (eq_of_ring_hom_complex_lem_80 A t (c := ⟨_, A.aux_mem_lem_1739 l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, aux_sym_4369, is, aux_sym_3994, aux_sym_403⟩ := A.aux_sym_7444 j p e hp.out e0 _ ((residue _).comp ε) (mem_of_subring_lem_27 A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := aux_sym_8706 A P b
        have := (aux_eq_lem_5129 (u y _ (t ⟨_, A.aux_mem_lem_64 b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ aux_decl_686.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (aux_sym_9403 _ _ φ aux_sym_4369).1 v.V ε z aux_sym_3994
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := ring_hom_iff_lem_4 A P aux_sym_7045 aux_sym_4832 new aux_sym_1018 aux_sym_4369 is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (aux_lem_21176 (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, aux_eq_lem_5129 (aux_sym_1466 x' w)]
    exact sub_eq_zero.2 (aux_sym_403 r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact aux_sym_36 A P sat h

end aux_sym_6671.aux_sym_2206.AuxNs195

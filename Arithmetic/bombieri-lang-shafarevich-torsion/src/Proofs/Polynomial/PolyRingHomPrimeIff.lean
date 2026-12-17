import Proofs.Polynomial.PolyRingHomAlgHomExists
import Proofs.Computability.RingHomAlgHomPrimeLe

namespace aux_sym_9224.AuxNs6566

open aux_sym_7783 Filter

theorem eventually_iff_of_prime_filter_lem {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → aux_sym_4014 → PadicAlgCl p}
    {e : aux_sym_4014 → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : aux_sym_7387) (s : ℕ → aux_sym_4014) :
    ∀ᶠ i in F, (φ.aux_sym_305 p fun k => w i (s k)) ↔ φ.aux_sym_305 p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.aux_sym_293 + 1) => h (s k)] with i hi
  exact iff_of_prime_lem_16 φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem eq_of_list_lem_43 (xs : List aux_sym_4014) : {aux_sym_7479 | ∃ g : RingAut aux_sym_4014, xs.map g = aux_sym_7479}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite aux_sym_4014).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : aux_sym_4014 →+* aux_sym_4014).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem eq_of_list_lem_2 {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable aux_sym_4014] {A : Type} [Primcodable A]

theorem computable_eq_zero_lem_2 : ∃ (c : aux_sym_4014 → ℕ) (s : ℕ → aux_sym_4014), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    aux_lem_591 (aux_eq_lem_7371 id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [ComputableClass]

theorem ring_hom_prime_exists_of_computable_lem_2 (h : primeDef_19) {c : aux_sym_4014 → ℕ} {s : ℕ → aux_sym_4014} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (aux_sym_4014 → PadicAlgCl p) → Prop}
    (hR : AuxNs344 fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : aux_sym_4014 →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : AuxNs2075 fun (x : (A × List (aux_sym_4014 × aux_sym_4014)) × aux_sym_4014 × aux_sym_4014) _ _ v => v (c x.2.1) :=
    AuxNs2075.aux_sym_353 (by fun_prop)
  have v2 : AuxNs2075 fun (x : (A × List (aux_sym_4014 × aux_sym_4014)) × aux_sym_4014 × aux_sym_4014) _ _ v => v (c x.2.2) :=
    AuxNs2075.aux_sym_353 (by fun_prop)
  have v3 : AuxNs2075 fun (x : (A × List (aux_sym_4014 × aux_sym_4014)) × aux_sym_4014 × aux_sym_4014) _ _ v => v (c (x.2.1 + x.2.2)) :=
    AuxNs2075.aux_sym_353 (by fun_prop)
  have aux_sym_5719 : AuxNs2075 fun (x : (A × List (aux_sym_4014 × aux_sym_4014)) × aux_sym_4014 × aux_sym_4014) _ _ v => v (c (x.2.1 * x.2.2)) :=
    AuxNs2075.aux_sym_353 (by fun_prop)
  have h1 := aux_lem_8759 h ((((AuxNs2075.aux_sym_353 (const (c 1))).eq AuxNs2075.aux_sym_62).aux_decl_400
    (((v3.eq (v1.add v2)).aux_decl_400 (aux_sym_5719.eq (v1.mul v2))).mem_of_computable_list_lem_5 Computable.snd)).aux_decl_400
    (hR.index Computable.fst))
  refine (AuxNs3469.aux_exists_lem_440 (aux_lem_18339 h1.not (g := fun y : (ℕ × A) × List (aux_sym_4014 × aux_sym_4014) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (aux_sym_4014 × aux_sym_4014), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v aux_sym_6589 using hh'
    have aux_sym_5336 : ∀ y : aux_sym_4014 × aux_sym_4014, ∀ᶠ S : Finset (aux_sym_4014 × aux_sym_4014) in
        (Ultrafilter.of (atTop : Filter (Finset (aux_sym_4014 × aux_sym_4014))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := aux_lem_376 (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (aux_sym_6589 S).1.1)
      (fun a b => (aux_sym_5336 (a, b)).mono fun S hS => ((aux_sym_6589 S).1.2 _ hS).1)
      (fun a b => (aux_sym_5336 (a, b)).mono fun S hS => ((aux_sym_6589 S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (eventually_iff_of_prime_filter_lem (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (aux_sym_6589 S).2⟩

theorem ring_hom_prime_exists_of_computable_lem (h : primeDef_19) (hc : listDef_9) {P : primeDef_38 A} (hP : AuxNs344 P)
    {xs : A → List aux_sym_4014} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : aux_sym_4014 →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := computable_eq_zero_lem_2
  have aux_sym_5336 : AuxNs344 fun (y : A × List aux_sym_4014) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List aux_sym_4014 => y.2.map c) (by fun_prop)).aux_lem_20008
      fun y p _ v => by simp only [eq_of_list_lem_2 h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ring_hom_prime_exists_of_computable_lem_2 h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (aux_sym_5336.index (id'.pair hxs))⟩
  have aux_sym_5555 := ring_hom_prime_exists_of_computable_lem_2 h h1 h3
    (R := fun (y : A × List (List aux_sym_4014)) p _ w => ∀ aux_sym_7479 ∈ y.2, ¬ P y.1 p fun i => w (aux_sym_7479.getD i 0))
    ((aux_sym_5336.index (g := fun y : (A × List (List aux_sym_4014)) × List aux_sym_4014 => (y.1.1, y.2))
      (by fun_prop)).aux_decl_246.mem_of_computable_list_lem_5 Computable.snd)
  have aux_sym_3657 : ComputablePred fun y : (ℕ × A) × List (List aux_sym_4014) =>
      y.1.1.Prime ∧ ∀ aux_sym_7479 ∈ y.2, ∃ g : RingAut aux_sym_4014, (xs y.1.2).map g = aux_sym_7479 :=
    aux_lem_30575 (prime_of_computable_lem (by fun_prop))
      (mem_of_computable_list_lem (r := fun (y : (ℕ × A) × List (List aux_sym_4014)) aux_sym_7479 => ∃ g : RingAut aux_sym_4014, (xs y.1.2).map g = aux_sym_7479)
        (aux_lem_18339 hc (g := fun z : ((ℕ × A) × List (List aux_sym_4014)) × List aux_sym_4014 => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (AuxNs3469.aux_exists_lem_63 (AuxNs3469.aux_lem_24742 aux_sym_3657.to_re (AuxNs3469.of_computable_lem_51 aux_sym_5555
    (g := fun y : (ℕ × A) × List (List aux_sym_4014) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', aux_sym_240 x.1, fun aux_sym_7479 hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY aux_sym_7479 hy
    refine hh ⟨hp', (aux_sym_240 x.1).comp (g : aux_sym_4014 →+* aux_sym_4014), ?_⟩
    simp only [eq_of_list_lem_2 (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(eq_of_list_lem_43 (xs x.2)).toFinset.toList, ⟨hp.out, fun aux_sym_7479 hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', aux_sym_7719⟩
    obtain ⟨g, rfl⟩ := aux_eq_lem_4319 e' e
    refine aux_sym_7719 ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [eq_of_list_lem_2 (map_zero g)]
    exact he

theorem aux_lem_15662 (h : primeDef_19) (hc : listDef_9) : ∃ e : AuxNs2209, primeListDef_5 e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List aux_sym_4014) × Bool) → List aux_sym_4014, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have aux_sym_5270 : Computable fun y : List ((ℕ × List aux_sym_4014) × Bool) × (ℕ × List aux_sym_4014) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computable_lem_4 (hxs.comp (aux_decl_90 Computable.fst)) Computable.snd)
  have aux_sym_5336 := ring_hom_prime_exists_of_computable_lem h hc ((((aux_sym_10631 h).comp (aux_decl_90 (aux_decl_90 Computable.snd)) aux_sym_5270).iff
    (AuxNs344.const (aux_eq_lem_7371 (snd Computable.snd) (const true)))).mem_of_computable_list_lem_5 id') hxs
  obtain ⟨e, he⟩ := aux_lem_24378 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => aux_sym_4014 →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List aux_sym_4014) e => ∃ φ : aux_sym_7387, φ.aux_sym_293 = q.1 ∧ φ.aux_sym_305 p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨aux_sym_240 p⟩)
    (aux_sym_5336.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [eq_of_list_lem_2 (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := aux_lem_376 (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : aux_sym_7387, φ.aux_sym_293 = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [eventually_iff_of_prime_filter_lem he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [aux_sym_7387.aux_lem_21362 (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    aux_lem_18339 he (g := fun x : (ℕ × ℕ) × List aux_sym_4014 => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end aux_sym_9224.AuxNs6566

namespace aux_sym_9224

theorem aux_lem_15662 [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] (h : primeDef_19) (hc : listDef_9) :
    ∃ e : AuxNs2209, primeListDef_5 e :=
  AuxNs6566.aux_lem_15662 h hc

end aux_sym_9224

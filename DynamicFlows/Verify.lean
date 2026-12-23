/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows

#check @DynamicFlows.originalRate
#print axioms DynamicFlows.originalRate

#check @DynamicFlows.finalRate
#print axioms DynamicFlows.finalRate

#check @DynamicFlows.rateDifference
#print axioms DynamicFlows.rateDifference

#check @DynamicFlows.staticExists
#print axioms DynamicFlows.staticExists

#check @DynamicFlows.staticGap
#print axioms DynamicFlows.staticGap

#check @DynamicFlows.staticTie
#print axioms DynamicFlows.staticTie

#check @DynamicFlows.bitSort
#print axioms DynamicFlows.bitSort

#check @DynamicFlows.staticSubmodular
#print axioms DynamicFlows.staticSubmodular

#check @DynamicFlows.admissibleMeet
#print axioms DynamicFlows.admissibleMeet

#check @DynamicFlows.admissibleJoin
#print axioms DynamicFlows.admissibleJoin

#check @DynamicFlows.closedMinima
#print axioms DynamicFlows.closedMinima

#check @DynamicFlows.extremeMinima
#print axioms DynamicFlows.extremeMinima

#check @DynamicFlows.incomparableEnds
#print axioms DynamicFlows.incomparableEnds

#check @DynamicFlows.transitionSides
#print axioms DynamicFlows.transitionSides

#check @DynamicFlows.windowIntegrable
#print axioms DynamicFlows.windowIntegrable

#check @DynamicFlows.groupCost
#print axioms DynamicFlows.groupCost

#check @DynamicFlows.optimalGroups
#print axioms DynamicFlows.optimalGroups

#check @DynamicFlows.pathBill
#print axioms DynamicFlows.pathBill

#check @DynamicFlows.groupsValid
#print axioms DynamicFlows.groupsValid

#check @DynamicFlows.billComparison
#print axioms DynamicFlows.billComparison

#check @DynamicFlows.completeBill
#print axioms DynamicFlows.completeBill

#check @DynamicFlows.completeGroups
#print axioms DynamicFlows.completeGroups

#check @DynamicFlows.lastGroups
#print axioms DynamicFlows.lastGroups

#check @DynamicFlows.sampleInterval
#print axioms DynamicFlows.sampleInterval

#check @DynamicFlows.noFreshWindow
#print axioms DynamicFlows.noFreshWindow

#check @DynamicFlows.freshImpossible
#print axioms DynamicFlows.freshImpossible

#check @DynamicFlows.spliceValid
#print axioms DynamicFlows.spliceValid

#check @DynamicFlows.chargeCongr
#print axioms DynamicFlows.chargeCongr

#check @DynamicFlows.spliceCharge
#print axioms DynamicFlows.spliceCharge

#check @DynamicFlows.extensionPadded
#print axioms DynamicFlows.extensionPadded

#check @DynamicFlows.paddedStable
#print axioms DynamicFlows.paddedStable

#check @DynamicFlows.extensionStable
#print axioms DynamicFlows.extensionStable

#check @DynamicFlows.nestedIncrease
#print axioms DynamicFlows.nestedIncrease

#check @DynamicFlows.nestedSides
#print axioms DynamicFlows.nestedSides

#check @DynamicFlows.scheduleDirection
#print axioms DynamicFlows.scheduleDirection

#check @DynamicFlows.instantMem
#print axioms DynamicFlows.instantMem

#check @DynamicFlows.instantValid
#print axioms DynamicFlows.instantValid

#check @DynamicFlows.instantDensity
#print axioms DynamicFlows.instantDensity

#check @DynamicFlows.instantMinimum
#print axioms DynamicFlows.instantMinimum

#check @DynamicFlows.instantCost
#print axioms DynamicFlows.instantCost

#check @DynamicFlows.instantExtension
#print axioms DynamicFlows.instantExtension

#check @DynamicFlows.zeroDelaySolution
#print axioms DynamicFlows.zeroDelaySolution

#check @DynamicFlows.bestBill
#print axioms DynamicFlows.bestBill

#check @DynamicFlows.planGroups
#print axioms DynamicFlows.planGroups

#check @DynamicFlows.pathMinimum
#print axioms DynamicFlows.pathMinimum

#check @DynamicFlows.pathStatic
#print axioms DynamicFlows.pathStatic

#check @DynamicFlows.pathAffine
#print axioms DynamicFlows.pathAffine

#check @DynamicFlows.pathAgreement
#print axioms DynamicFlows.pathAgreement

#check @DynamicFlows.pathExtension
#print axioms DynamicFlows.pathExtension

#check @DynamicFlows.pathSurrounding
#print axioms DynamicFlows.pathSurrounding

#check @DynamicFlows.riseSort
#print axioms DynamicFlows.riseSort

#check @DynamicFlows.fallSort
#print axioms DynamicFlows.fallSort

#check @DynamicFlows.balance
#print axioms DynamicFlows.balance

#check @DynamicFlows.balancedExists
#print axioms DynamicFlows.balancedExists

#check @DynamicFlows.middleBound
#print axioms DynamicFlows.middleBound

#check @DynamicFlows.excessRise
#print axioms DynamicFlows.excessRise

#check @DynamicFlows.excessFall
#print axioms DynamicFlows.excessFall

#check @DynamicFlows.formMinimum
#print axioms DynamicFlows.formMinimum

#check @DynamicFlows.tieSides
#print axioms DynamicFlows.tieSides

#check @DynamicFlows.transitionCosts
#print axioms DynamicFlows.transitionCosts

#check @DynamicFlows.middleOptimum
#print axioms DynamicFlows.middleOptimum

#check @DynamicFlows.generalSchedule
#print axioms DynamicFlows.generalSchedule

#check @DynamicFlows.generalOptimum
#print axioms DynamicFlows.generalOptimum

#check @DynamicFlows.surrounding
#print axioms DynamicFlows.surrounding

#check @DynamicFlows.oneChange
#print axioms DynamicFlows.oneChange

#check @DynamicFlows.Balanced.atH
#print axioms DynamicFlows.Balanced.atH

#check @DynamicFlows.Balanced.atL
#print axioms DynamicFlows.Balanced.atL

#check @DynamicFlows.Balanced.ends
#print axioms DynamicFlows.Balanced.ends

#check @DynamicFlows.Balanced.high
#print axioms DynamicFlows.Balanced.high

#check @DynamicFlows.Balanced.low
#print axioms DynamicFlows.Balanced.low

#check @DynamicFlows.Balanced.meetJoin
#print axioms DynamicFlows.Balanced.meetJoin

#check @DynamicFlows.Balanced.optAt
#print axioms DynamicFlows.Balanced.optAt

#check @DynamicFlows.Blocked.not_mem
#print axioms DynamicFlows.Blocked.not_mem

#check @DynamicFlows.Cmd.computable
#print axioms DynamicFlows.Cmd.computable

#check @DynamicFlows.Does.again
#print axioms DynamicFlows.Does.again

#check @DynamicFlows.Does.mono
#print axioms DynamicFlows.Does.mono

#check @DynamicFlows.Does.pop
#print axioms DynamicFlows.Does.pop

#check @DynamicFlows.Does.push
#print axioms DynamicFlows.Does.push

#check @DynamicFlows.Does.seq
#print axioms DynamicFlows.Does.seq

#check @DynamicFlows.Does.skip
#print axioms DynamicFlows.Does.skip

#check @DynamicFlows.Does.stop
#print axioms DynamicFlows.Does.stop

#check @DynamicFlows.Grown.congr
#print axioms DynamicFlows.Grown.congr

#check @DynamicFlows.Grown.cut_pull
#print axioms DynamicFlows.Grown.cut_pull

#check @DynamicFlows.Grown.length_le
#print axioms DynamicFlows.Grown.length_le

#check @DynamicFlows.Grown.lt
#print axioms DynamicFlows.Grown.lt

#check @DynamicFlows.Grown.nodup
#print axioms DynamicFlows.Grown.nodup

#check @DynamicFlows.Grown.root_mem
#print axioms DynamicFlows.Grown.root_mem

#check @DynamicFlows.PolyBound.add
#print axioms DynamicFlows.PolyBound.add

#check @DynamicFlows.PolyBound.augBound
#print axioms DynamicFlows.PolyBound.augBound

#check @DynamicFlows.PolyBound.const
#print axioms DynamicFlows.PolyBound.const

#check @DynamicFlows.PolyBound.length
#print axioms DynamicFlows.PolyBound.length

#check @DynamicFlows.PolyBound.moveBound
#print axioms DynamicFlows.PolyBound.moveBound

#check @DynamicFlows.PolyBound.mul
#print axioms DynamicFlows.PolyBound.mul

#check @DynamicFlows.PolyBound.of_le
#print axioms DynamicFlows.PolyBound.of_le

#check @DynamicFlows.PolyBound.size
#print axioms DynamicFlows.PolyBound.size

#check @DynamicFlows.PolyBound.spread
#print axioms DynamicFlows.PolyBound.spread

#check @DynamicFlows.PolyBound.treeBound
#print axioms DynamicFlows.PolyBound.treeBound

#check @DynamicFlows.PolyBound.val
#print axioms DynamicFlows.PolyBound.val

#check @DynamicFlows.PolyTime.add
#print axioms DynamicFlows.PolyTime.add

#check @DynamicFlows.PolyTime.all
#print axioms DynamicFlows.PolyTime.all

#check @DynamicFlows.PolyTime.and
#print axioms DynamicFlows.PolyTime.and

#check @DynamicFlows.PolyTime.answer
#print axioms DynamicFlows.PolyTime.answer

#check @DynamicFlows.PolyTime.any
#print axioms DynamicFlows.PolyTime.any

#check @DynamicFlows.PolyTime.append
#print axioms DynamicFlows.PolyTime.append

#check @DynamicFlows.PolyTime.arcs
#print axioms DynamicFlows.PolyTime.arcs

#check @DynamicFlows.PolyTime.at2
#print axioms DynamicFlows.PolyTime.at2

#check @DynamicFlows.PolyTime.aug
#print axioms DynamicFlows.PolyTime.aug

#check @DynamicFlows.PolyTime.bend
#print axioms DynamicFlows.PolyTime.bend

#check @DynamicFlows.PolyTime.beq
#print axioms DynamicFlows.PolyTime.beq

#check @DynamicFlows.PolyTime.bit
#print axioms DynamicFlows.PolyTime.bit

#check @DynamicFlows.PolyTime.bitAt
#print axioms DynamicFlows.PolyTime.bitAt

#check @DynamicFlows.PolyTime.bitFalse
#print axioms DynamicFlows.PolyTime.bitFalse

#check @DynamicFlows.PolyTime.bitTrue
#print axioms DynamicFlows.PolyTime.bitTrue

#check @DynamicFlows.PolyTime.bits
#print axioms DynamicFlows.PolyTime.bits

#check @DynamicFlows.PolyTime.bodd
#print axioms DynamicFlows.PolyTime.bodd

#check @DynamicFlows.PolyTime.both
#print axioms DynamicFlows.PolyTime.both

#check @DynamicFlows.PolyTime.branch
#print axioms DynamicFlows.PolyTime.branch

#check @DynamicFlows.PolyTime.cand
#print axioms DynamicFlows.PolyTime.cand

#check @DynamicFlows.PolyTime.capUnit
#print axioms DynamicFlows.PolyTime.capUnit

#check @DynamicFlows.PolyTime.closing
#print axioms DynamicFlows.PolyTime.closing

#check @DynamicFlows.PolyTime.comp'
#print axioms DynamicFlows.PolyTime.comp'

#check @DynamicFlows.PolyTime.computable
#print axioms DynamicFlows.PolyTime.computable

#check @DynamicFlows.PolyTime.cond
#print axioms DynamicFlows.PolyTime.cond

#check @DynamicFlows.PolyTime.congr
#print axioms DynamicFlows.PolyTime.congr

#check @DynamicFlows.PolyTime.cons
#print axioms DynamicFlows.PolyTime.cons

#check @DynamicFlows.PolyTime.const'
#print axioms DynamicFlows.PolyTime.const'

#check @DynamicFlows.PolyTime.contains
#print axioms DynamicFlows.PolyTime.contains

#check @DynamicFlows.PolyTime.crossing
#print axioms DynamicFlows.PolyTime.crossing

#check @DynamicFlows.PolyTime.decide_and
#print axioms DynamicFlows.PolyTime.decide_and

#check @DynamicFlows.PolyTime.decide_coe
#print axioms DynamicFlows.PolyTime.decide_coe

#check @DynamicFlows.PolyTime.decide_coe_false
#print axioms DynamicFlows.PolyTime.decide_coe_false

#check @DynamicFlows.PolyTime.decide_congr
#print axioms DynamicFlows.PolyTime.decide_congr

#check @DynamicFlows.PolyTime.decide_eq
#print axioms DynamicFlows.PolyTime.decide_eq

#check @DynamicFlows.PolyTime.decide_le
#print axioms DynamicFlows.PolyTime.decide_le

#check @DynamicFlows.PolyTime.decide_lt
#print axioms DynamicFlows.PolyTime.decide_lt

#check @DynamicFlows.PolyTime.decide_mem
#print axioms DynamicFlows.PolyTime.decide_mem

#check @DynamicFlows.PolyTime.decide_neg
#print axioms DynamicFlows.PolyTime.decide_neg

#check @DynamicFlows.PolyTime.decide_not
#print axioms DynamicFlows.PolyTime.decide_not

#check @DynamicFlows.PolyTime.decide_or
#print axioms DynamicFlows.PolyTime.decide_or

#check @DynamicFlows.PolyTime.delaySum
#print axioms DynamicFlows.PolyTime.delaySum

#check @DynamicFlows.PolyTime.delayUnit
#print axioms DynamicFlows.PolyTime.delayUnit

#check @DynamicFlows.PolyTime.den
#print axioms DynamicFlows.PolyTime.den

#check @DynamicFlows.PolyTime.descend
#print axioms DynamicFlows.PolyTime.descend

#check @DynamicFlows.PolyTime.dip
#print axioms DynamicFlows.PolyTime.dip

#check @DynamicFlows.PolyTime.div
#print axioms DynamicFlows.PolyTime.div

#check @DynamicFlows.PolyTime.div2
#print axioms DynamicFlows.PolyTime.div2

#check @DynamicFlows.PolyTime.divMod
#print axioms DynamicFlows.PolyTime.divMod

#check @DynamicFlows.PolyTime.does_foldBody
#print axioms DynamicFlows.PolyTime.does_foldBody

#check @DynamicFlows.PolyTime.does_foldLoop
#print axioms DynamicFlows.PolyTime.does_foldLoop

#check @DynamicFlows.PolyTime.drift
#print axioms DynamicFlows.PolyTime.drift

#check @DynamicFlows.PolyTime.drop
#print axioms DynamicFlows.PolyTime.drop

#check @DynamicFlows.PolyTime.enc'
#print axioms DynamicFlows.PolyTime.enc'

#check @DynamicFlows.PolyTime.encOut
#print axioms DynamicFlows.PolyTime.encOut

#check @DynamicFlows.PolyTime.encSchedule
#print axioms DynamicFlows.PolyTime.encSchedule

#check @DynamicFlows.PolyTime.energy
#print axioms DynamicFlows.PolyTime.energy

#check @DynamicFlows.PolyTime.extreme
#print axioms DynamicFlows.PolyTime.extreme

#check @DynamicFlows.PolyTime.falling
#print axioms DynamicFlows.PolyTime.falling

#check @DynamicFlows.PolyTime.filter
#print axioms DynamicFlows.PolyTime.filter

#check @DynamicFlows.PolyTime.flatMap
#print axioms DynamicFlows.PolyTime.flatMap

#check @DynamicFlows.PolyTime.flatten
#print axioms DynamicFlows.PolyTime.flatten

#check @DynamicFlows.PolyTime.foldl
#print axioms DynamicFlows.PolyTime.foldl

#check @DynamicFlows.PolyTime.foldl_bounded
#print axioms DynamicFlows.PolyTime.foldl_bounded

#check @DynamicFlows.PolyTime.foldl_grow
#print axioms DynamicFlows.PolyTime.foldl_grow

#check @DynamicFlows.PolyTime.foldl_inv
#print axioms DynamicFlows.PolyTime.foldl_inv

#check @DynamicFlows.PolyTime.foldl_of_prefix
#print axioms DynamicFlows.PolyTime.foldl_of_prefix

#check @DynamicFlows.PolyTime.foldr
#print axioms DynamicFlows.PolyTime.foldr

#check @DynamicFlows.PolyTime.fst
#print axioms DynamicFlows.PolyTime.fst

#check @DynamicFlows.PolyTime.full
#print axioms DynamicFlows.PolyTime.full

#check @DynamicFlows.PolyTime.gcd
#print axioms DynamicFlows.PolyTime.gcd

#check @DynamicFlows.PolyTime.getD
#print axioms DynamicFlows.PolyTime.getD

#check @DynamicFlows.PolyTime.getElem?
#print axioms DynamicFlows.PolyTime.getElem?

#check @DynamicFlows.PolyTime.grow
#print axioms DynamicFlows.PolyTime.grow

#check @DynamicFlows.PolyTime.head?
#print axioms DynamicFlows.PolyTime.head?

#check @DynamicFlows.PolyTime.headD
#print axioms DynamicFlows.PolyTime.headD

#check @DynamicFlows.PolyTime.high
#print axioms DynamicFlows.PolyTime.high

#check @DynamicFlows.PolyTime.highValue
#print axioms DynamicFlows.PolyTime.highValue

#check @DynamicFlows.PolyTime.hinge
#print axioms DynamicFlows.PolyTime.hinge

#check @DynamicFlows.PolyTime.id'
#print axioms DynamicFlows.PolyTime.id'

#check @DynamicFlows.PolyTime.improve
#print axioms DynamicFlows.PolyTime.improve

#check @DynamicFlows.PolyTime.inside
#print axioms DynamicFlows.PolyTime.inside

#check @DynamicFlows.PolyTime.intCast
#print axioms DynamicFlows.PolyTime.intCast

#check @DynamicFlows.PolyTime.int_add
#print axioms DynamicFlows.PolyTime.int_add

#check @DynamicFlows.PolyTime.int_decide_le
#print axioms DynamicFlows.PolyTime.int_decide_le

#check @DynamicFlows.PolyTime.int_decide_lt
#print axioms DynamicFlows.PolyTime.int_decide_lt

#check @DynamicFlows.PolyTime.int_max
#print axioms DynamicFlows.PolyTime.int_max

#check @DynamicFlows.PolyTime.int_min
#print axioms DynamicFlows.PolyTime.int_min

#check @DynamicFlows.PolyTime.int_mul
#print axioms DynamicFlows.PolyTime.int_mul

#check @DynamicFlows.PolyTime.int_neg
#print axioms DynamicFlows.PolyTime.int_neg

#check @DynamicFlows.PolyTime.int_sub
#print axioms DynamicFlows.PolyTime.int_sub

#check @DynamicFlows.PolyTime.int_sum
#print axioms DynamicFlows.PolyTime.int_sum

#check @DynamicFlows.PolyTime.intercept
#print axioms DynamicFlows.PolyTime.intercept

#check @DynamicFlows.PolyTime.isEmpty
#print axioms DynamicFlows.PolyTime.isEmpty

#check @DynamicFlows.PolyTime.isNone
#print axioms DynamicFlows.PolyTime.isNone

#check @DynamicFlows.PolyTime.isSome
#print axioms DynamicFlows.PolyTime.isSome

#check @DynamicFlows.PolyTime.ite
#print axioms DynamicFlows.PolyTime.ite

#check @DynamicFlows.PolyTime.iterate
#print axioms DynamicFlows.PolyTime.iterate

#check @DynamicFlows.PolyTime.iterate_inv
#print axioms DynamicFlows.PolyTime.iterate_inv

#check @DynamicFlows.PolyTime.iterate_of_bound
#print axioms DynamicFlows.PolyTime.iterate_of_bound

#check @DynamicFlows.PolyTime.joins
#print axioms DynamicFlows.PolyTime.joins

#check @DynamicFlows.PolyTime.leaves
#print axioms DynamicFlows.PolyTime.leaves

#check @DynamicFlows.PolyTime.length
#print axioms DynamicFlows.PolyTime.length

#check @DynamicFlows.PolyTime.lift
#print axioms DynamicFlows.PolyTime.lift

#check @DynamicFlows.PolyTime.listCase
#print axioms DynamicFlows.PolyTime.listCase

#check @DynamicFlows.PolyTime.low
#print axioms DynamicFlows.PolyTime.low

#check @DynamicFlows.PolyTime.lowValue
#print axioms DynamicFlows.PolyTime.lowValue

#check @DynamicFlows.PolyTime.map
#print axioms DynamicFlows.PolyTime.map

#check @DynamicFlows.PolyTime.midRate
#print axioms DynamicFlows.PolyTime.midRate

#check @DynamicFlows.PolyTime.minCut
#print axioms DynamicFlows.PolyTime.minCut

#check @DynamicFlows.PolyTime.mkRat'
#print axioms DynamicFlows.PolyTime.mkRat'

#check @DynamicFlows.PolyTime.mk_add
#print axioms DynamicFlows.PolyTime.mk_add

#check @DynamicFlows.PolyTime.mk_length
#print axioms DynamicFlows.PolyTime.mk_length

#check @DynamicFlows.PolyTime.mk_min
#print axioms DynamicFlows.PolyTime.mk_min

#check @DynamicFlows.PolyTime.mk_mul
#print axioms DynamicFlows.PolyTime.mk_mul

#check @DynamicFlows.PolyTime.mk_size
#print axioms DynamicFlows.PolyTime.mk_size

#check @DynamicFlows.PolyTime.mk_sub
#print axioms DynamicFlows.PolyTime.mk_sub

#check @DynamicFlows.PolyTime.mk_val
#print axioms DynamicFlows.PolyTime.mk_val

#check @DynamicFlows.PolyTime.mod
#print axioms DynamicFlows.PolyTime.mod

#check @DynamicFlows.PolyTime.moved
#print axioms DynamicFlows.PolyTime.moved

#check @DynamicFlows.PolyTime.mul
#print axioms DynamicFlows.PolyTime.mul

#check @DynamicFlows.PolyTime.natAbs
#print axioms DynamicFlows.PolyTime.natAbs

#check @DynamicFlows.PolyTime.natCode
#print axioms DynamicFlows.PolyTime.natCode

#check @DynamicFlows.PolyTime.natSize
#print axioms DynamicFlows.PolyTime.natSize

#check @DynamicFlows.PolyTime.nat_max
#print axioms DynamicFlows.PolyTime.nat_max

#check @DynamicFlows.PolyTime.nat_min
#print axioms DynamicFlows.PolyTime.nat_min

#check @DynamicFlows.PolyTime.netArcs
#print axioms DynamicFlows.PolyTime.netArcs

#check @DynamicFlows.PolyTime.newRate
#print axioms DynamicFlows.PolyTime.newRate

#check @DynamicFlows.PolyTime.not
#print axioms DynamicFlows.PolyTime.not

#check @DynamicFlows.PolyTime.num
#print axioms DynamicFlows.PolyTime.num

#check @DynamicFlows.PolyTime.ofBits'
#print axioms DynamicFlows.PolyTime.ofBits'

#check @DynamicFlows.PolyTime.ofDigits'
#print axioms DynamicFlows.PolyTime.ofDigits'

#check @DynamicFlows.PolyTime.ofSign
#print axioms DynamicFlows.PolyTime.ofSign

#check @DynamicFlows.PolyTime.of_enc
#print axioms DynamicFlows.PolyTime.of_enc

#check @DynamicFlows.PolyTime.of_enc_eq
#print axioms DynamicFlows.PolyTime.of_enc_eq

#check @DynamicFlows.PolyTime.oldRate
#print axioms DynamicFlows.PolyTime.oldRate

#check @DynamicFlows.PolyTime.opening
#print axioms DynamicFlows.PolyTime.opening

#check @DynamicFlows.PolyTime.optionCase
#print axioms DynamicFlows.PolyTime.optionCase

#check @DynamicFlows.PolyTime.optionGetD
#print axioms DynamicFlows.PolyTime.optionGetD

#check @DynamicFlows.PolyTime.optionMap
#print axioms DynamicFlows.PolyTime.optionMap

#check @DynamicFlows.PolyTime.or
#print axioms DynamicFlows.PolyTime.or

#check @DynamicFlows.PolyTime.pair
#print axioms DynamicFlows.PolyTime.pair

#check @DynamicFlows.PolyTime.pairs
#print axioms DynamicFlows.PolyTime.pairs

#check @DynamicFlows.PolyTime.part
#print axioms DynamicFlows.PolyTime.part

#check @DynamicFlows.PolyTime.pot
#print axioms DynamicFlows.PolyTime.pot

#check @DynamicFlows.PolyTime.pow
#print axioms DynamicFlows.PolyTime.pow

#check @DynamicFlows.PolyTime.prod
#print axioms DynamicFlows.PolyTime.prod

#check @DynamicFlows.PolyTime.range
#print axioms DynamicFlows.PolyTime.range

#check @DynamicFlows.PolyTime.range_length
#print axioms DynamicFlows.PolyTime.range_length

#check @DynamicFlows.PolyTime.ratCastInt
#print axioms DynamicFlows.PolyTime.ratCastInt

#check @DynamicFlows.PolyTime.ratCastNat
#print axioms DynamicFlows.PolyTime.ratCastNat

#check @DynamicFlows.PolyTime.ratCode
#print axioms DynamicFlows.PolyTime.ratCode

#check @DynamicFlows.PolyTime.rat_add
#print axioms DynamicFlows.PolyTime.rat_add

#check @DynamicFlows.PolyTime.rat_decide_le
#print axioms DynamicFlows.PolyTime.rat_decide_le

#check @DynamicFlows.PolyTime.rat_decide_lt
#print axioms DynamicFlows.PolyTime.rat_decide_lt

#check @DynamicFlows.PolyTime.rat_div
#print axioms DynamicFlows.PolyTime.rat_div

#check @DynamicFlows.PolyTime.rat_inv
#print axioms DynamicFlows.PolyTime.rat_inv

#check @DynamicFlows.PolyTime.rat_max
#print axioms DynamicFlows.PolyTime.rat_max

#check @DynamicFlows.PolyTime.rat_min
#print axioms DynamicFlows.PolyTime.rat_min

#check @DynamicFlows.PolyTime.rat_mul
#print axioms DynamicFlows.PolyTime.rat_mul

#check @DynamicFlows.PolyTime.rat_neg
#print axioms DynamicFlows.PolyTime.rat_neg

#check @DynamicFlows.PolyTime.rat_sub
#print axioms DynamicFlows.PolyTime.rat_sub

#check @DynamicFlows.PolyTime.rawArc
#print axioms DynamicFlows.PolyTime.rawArc

#check @DynamicFlows.PolyTime.rawForm
#print axioms DynamicFlows.PolyTime.rawForm

#check @DynamicFlows.PolyTime.reach
#print axioms DynamicFlows.PolyTime.reach

#check @DynamicFlows.PolyTime.reachBound
#print axioms DynamicFlows.PolyTime.reachBound

#check @DynamicFlows.PolyTime.recenter
#print axioms DynamicFlows.PolyTime.recenter

#check @DynamicFlows.PolyTime.recode
#print axioms DynamicFlows.PolyTime.recode

#check @DynamicFlows.PolyTime.replicate
#print axioms DynamicFlows.PolyTime.replicate

#check @DynamicFlows.PolyTime.replicate_length
#print axioms DynamicFlows.PolyTime.replicate_length

#check @DynamicFlows.PolyTime.reroute
#print axioms DynamicFlows.PolyTime.reroute

#check @DynamicFlows.PolyTime.residual
#print axioms DynamicFlows.PolyTime.residual

#check @DynamicFlows.PolyTime.reverse
#print axioms DynamicFlows.PolyTime.reverse

#check @DynamicFlows.PolyTime.rising
#print axioms DynamicFlows.PolyTime.rising

#check @DynamicFlows.PolyTime.scaled
#print axioms DynamicFlows.PolyTime.scaled

#check @DynamicFlows.PolyTime.scales
#print axioms DynamicFlows.PolyTime.scales

#check @DynamicFlows.PolyTime.schedule
#print axioms DynamicFlows.PolyTime.schedule

#check @DynamicFlows.PolyTime.set
#print axioms DynamicFlows.PolyTime.set

#check @DynamicFlows.PolyTime.share
#print axioms DynamicFlows.PolyTime.share

#check @DynamicFlows.PolyTime.side
#print axioms DynamicFlows.PolyTime.side

#check @DynamicFlows.PolyTime.sideCode
#print axioms DynamicFlows.PolyTime.sideCode

#check @DynamicFlows.PolyTime.sideData
#print axioms DynamicFlows.PolyTime.sideData

#check @DynamicFlows.PolyTime.signBit
#print axioms DynamicFlows.PolyTime.signBit

#check @DynamicFlows.PolyTime.size_le
#print axioms DynamicFlows.PolyTime.size_le

#check @DynamicFlows.PolyTime.size_le₂
#print axioms DynamicFlows.PolyTime.size_le₂

#check @DynamicFlows.PolyTime.snd
#print axioms DynamicFlows.PolyTime.snd

#check @DynamicFlows.PolyTime.solve
#print axioms DynamicFlows.PolyTime.solve

#check @DynamicFlows.PolyTime.some'
#print axioms DynamicFlows.PolyTime.some'

#check @DynamicFlows.PolyTime.split
#print axioms DynamicFlows.PolyTime.split

#check @DynamicFlows.PolyTime.sub
#print axioms DynamicFlows.PolyTime.sub

#check @DynamicFlows.PolyTime.subFold
#print axioms DynamicFlows.PolyTime.subFold

#check @DynamicFlows.PolyTime.sum
#print axioms DynamicFlows.PolyTime.sum

#check @DynamicFlows.PolyTime.switch
#print axioms DynamicFlows.PolyTime.switch

#check @DynamicFlows.PolyTime.table
#print axioms DynamicFlows.PolyTime.table

#check @DynamicFlows.PolyTime.table_sum
#print axioms DynamicFlows.PolyTime.table_sum

#check @DynamicFlows.PolyTime.tail
#print axioms DynamicFlows.PolyTime.tail

#check @DynamicFlows.PolyTime.take
#print axioms DynamicFlows.PolyTime.take

#check @DynamicFlows.PolyTime.toList
#print axioms DynamicFlows.PolyTime.toList

#check @DynamicFlows.PolyTime.toNat
#print axioms DynamicFlows.PolyTime.toNat

#check @DynamicFlows.PolyTime.treeCode
#print axioms DynamicFlows.PolyTime.treeCode

#check @DynamicFlows.PolyTime.treeHead
#print axioms DynamicFlows.PolyTime.treeHead

#check @DynamicFlows.PolyTime.treeIsNil
#print axioms DynamicFlows.PolyTime.treeIsNil

#check @DynamicFlows.PolyTime.treeTail
#print axioms DynamicFlows.PolyTime.treeTail

#check @DynamicFlows.PolyTime.tries
#print axioms DynamicFlows.PolyTime.tries

#check @DynamicFlows.PolyTime.two_pow
#print axioms DynamicFlows.PolyTime.two_pow

#check @DynamicFlows.PolyTime.unaryUnits
#print axioms DynamicFlows.PolyTime.unaryUnits

#check @DynamicFlows.PolyTime.units
#print axioms DynamicFlows.PolyTime.units

#check @DynamicFlows.PolyTime.val
#print axioms DynamicFlows.PolyTime.val

#check @DynamicFlows.PolyTime.val'
#print axioms DynamicFlows.PolyTime.val'

#check @DynamicFlows.PolyTime.walk
#print axioms DynamicFlows.PolyTime.walk

#check @DynamicFlows.PolyTime.weight
#print axioms DynamicFlows.PolyTime.weight

#check @DynamicFlows.PolyTime.word_eq
#print axioms DynamicFlows.PolyTime.word_eq

#check @DynamicFlows.PolyTime.xor
#print axioms DynamicFlows.PolyTime.xor

#check @DynamicFlows.PolyTime.zip
#print axioms DynamicFlows.PolyTime.zip

#check @DynamicFlows.PolyTime.zipIdx
#print axioms DynamicFlows.PolyTime.zipIdx

#check @DynamicFlows.PolyTime.zipWith
#print axioms DynamicFlows.PolyTime.zipWith

#check @DynamicFlows.Reads.pair
#print axioms DynamicFlows.Reads.pair

#check @DynamicFlows.Run.length
#print axioms DynamicFlows.Run.length

#check @DynamicFlows.Run.steps
#print axioms DynamicFlows.Run.steps

#check @DynamicFlows.Shrinks.pair
#print axioms DynamicFlows.Shrinks.pair

#check @DynamicFlows.Tree.code_inj
#print axioms DynamicFlows.Tree.code_inj

#check @DynamicFlows.Tree.length_code
#print axioms DynamicFlows.Tree.length_code

#check @DynamicFlows.Tree.size_pos
#print axioms DynamicFlows.Tree.size_pos

#check @DynamicFlows.Unary.length_units
#print axioms DynamicFlows.Unary.length_units

#check @DynamicFlows.accounts
#print axioms DynamicFlows.accounts

#check @DynamicFlows.actualSummable
#print axioms DynamicFlows.actualSummable

#check @DynamicFlows.addStep_total
#print axioms DynamicFlows.addStep_total

#check @DynamicFlows.admissibleBetween
#print axioms DynamicFlows.admissibleBetween

#check @DynamicFlows.anchorFree
#print axioms DynamicFlows.anchorFree

#check @DynamicFlows.answerData
#print axioms DynamicFlows.answerData

#check @DynamicFlows.answerSpec
#print axioms DynamicFlows.answerSpec

#check @DynamicFlows.arcCount
#print axioms DynamicFlows.arcCount

#check @DynamicFlows.arcSort
#print axioms DynamicFlows.arcSort

#check @DynamicFlows.arcStep_iterate
#print axioms DynamicFlows.arcStep_iterate

#check @DynamicFlows.arcsData
#print axioms DynamicFlows.arcsData

#check @DynamicFlows.arcsMem
#print axioms DynamicFlows.arcsMem

#check @DynamicFlows.arcsRange
#print axioms DynamicFlows.arcsRange

#check @DynamicFlows.assembleValid
#print axioms DynamicFlows.assembleValid

#check @DynamicFlows.at2_table
#print axioms DynamicFlows.at2_table

#check @DynamicFlows.aug_blocked
#print axioms DynamicFlows.aug_blocked

#check @DynamicFlows.aug_cut
#print axioms DynamicFlows.aug_cut

#check @DynamicFlows.aug_shift
#print axioms DynamicFlows.aug_shift

#check @DynamicFlows.badLower
#print axioms DynamicFlows.badLower

#check @DynamicFlows.badUpper
#print axioms DynamicFlows.badUpper

#check @DynamicFlows.balancedData
#print axioms DynamicFlows.balancedData

#check @DynamicFlows.bend_cast
#print axioms DynamicFlows.bend_cast

#check @DynamicFlows.bitLe
#print axioms DynamicFlows.bitLe

#check @DynamicFlows.bitMono
#print axioms DynamicFlows.bitMono

#check @DynamicFlows.bitNonneg
#print axioms DynamicFlows.bitNonneg

#check @DynamicFlows.bitRange
#print axioms DynamicFlows.bitRange

#check @DynamicFlows.bitSum
#print axioms DynamicFlows.bitSum

#check @DynamicFlows.bitSummable
#print axioms DynamicFlows.bitSummable

#check @DynamicFlows.blockSum
#print axioms DynamicFlows.blockSum

#check @DynamicFlows.blocked_of_not_mem
#print axioms DynamicFlows.blocked_of_not_mem

#check @DynamicFlows.boxBound
#print axioms DynamicFlows.boxBound

#check @DynamicFlows.boxNonneg
#print axioms DynamicFlows.boxNonneg

#check @DynamicFlows.boxZero
#print axioms DynamicFlows.boxZero

#check @DynamicFlows.cand_le
#print axioms DynamicFlows.cand_le

#check @DynamicFlows.capCast
#print axioms DynamicFlows.capCast

#check @DynamicFlows.cellAt
#print axioms DynamicFlows.cellAt

#check @DynamicFlows.cellLe
#print axioms DynamicFlows.cellLe

#check @DynamicFlows.cellMeasurable
#print axioms DynamicFlows.cellMeasurable

#check @DynamicFlows.cellMono
#print axioms DynamicFlows.cellMono

#check @DynamicFlows.clampFirst
#print axioms DynamicFlows.clampFirst

#check @DynamicFlows.clampLast
#print axioms DynamicFlows.clampLast

#check @DynamicFlows.cleanBlock
#print axioms DynamicFlows.cleanBlock

#check @DynamicFlows.closingBound
#print axioms DynamicFlows.closingBound

#check @DynamicFlows.code_bool
#print axioms DynamicFlows.code_bool

#check @DynamicFlows.compress
#print axioms DynamicFlows.compress

#check @DynamicFlows.countCross
#print axioms DynamicFlows.countCross

#check @DynamicFlows.crossSummable
#print axioms DynamicFlows.crossSummable

#check @DynamicFlows.crossingRate
#print axioms DynamicFlows.crossingRate

#check @DynamicFlows.cut_congr
#print axioms DynamicFlows.cut_congr

#check @DynamicFlows.cut_le
#print axioms DynamicFlows.cut_le

#check @DynamicFlows.cut_reroute
#print axioms DynamicFlows.cut_reroute

#check @DynamicFlows.cut_share
#print axioms DynamicFlows.cut_share

#check @DynamicFlows.cut_table
#print axioms DynamicFlows.cut_table

#check @DynamicFlows.cut_table_sum
#print axioms DynamicFlows.cut_table_sum

#check @DynamicFlows.cut_term_le
#print axioms DynamicFlows.cut_term_le

#check @DynamicFlows.cut_weight
#print axioms DynamicFlows.cut_weight

#check @DynamicFlows.decodeNet_encNet
#print axioms DynamicFlows.decodeNet_encNet

#check @DynamicFlows.delayBound
#print axioms DynamicFlows.delayBound

#check @DynamicFlows.delaySumData
#print axioms DynamicFlows.delaySumData

#check @DynamicFlows.descend_spec
#print axioms DynamicFlows.descend_spec

#check @DynamicFlows.dip_cast
#print axioms DynamicFlows.dip_cast

#check @DynamicFlows.does_drop0
#print axioms DynamicFlows.does_drop0

#check @DynamicFlows.does_dumpWord
#print axioms DynamicFlows.does_dumpWord

#check @DynamicFlows.does_dup0
#print axioms DynamicFlows.does_dup0

#check @DynamicFlows.does_emit
#print axioms DynamicFlows.does_emit

#check @DynamicFlows.does_loadWord
#print axioms DynamicFlows.does_loadWord

#check @DynamicFlows.does_move0
#print axioms DynamicFlows.does_move0

#check @DynamicFlows.does_move1
#print axioms DynamicFlows.does_move1

#check @DynamicFlows.does_note
#print axioms DynamicFlows.does_note

#check @DynamicFlows.does_pushAll
#print axioms DynamicFlows.does_pushAll

#check @DynamicFlows.does_pushBit
#print axioms DynamicFlows.does_pushBit

#check @DynamicFlows.does_readBit
#print axioms DynamicFlows.does_readBit

#check @DynamicFlows.does_scan
#print axioms DynamicFlows.does_scan

#check @DynamicFlows.does_scanStep_cons
#print axioms DynamicFlows.does_scanStep_cons

#check @DynamicFlows.does_scanStep_nil
#print axioms DynamicFlows.does_scanStep_nil

#check @DynamicFlows.does_scan_loop
#print axioms DynamicFlows.does_scan_loop

#check @DynamicFlows.does_xfer
#print axioms DynamicFlows.does_xfer

#check @DynamicFlows.edgeLt
#print axioms DynamicFlows.edgeLt

#check @DynamicFlows.edgeMeasurable
#print axioms DynamicFlows.edgeMeasurable

#check @DynamicFlows.emptyBand
#print axioms DynamicFlows.emptyBand

#check @DynamicFlows.enc_cons
#print axioms DynamicFlows.enc_cons

#check @DynamicFlows.enc_nil
#print axioms DynamicFlows.enc_nil

#check @DynamicFlows.enc_pair
#print axioms DynamicFlows.enc_pair

#check @DynamicFlows.enc_val
#print axioms DynamicFlows.enc_val

#check @DynamicFlows.energyAppend
#print axioms DynamicFlows.energyAppend

#check @DynamicFlows.energyCons
#print axioms DynamicFlows.energyCons

#check @DynamicFlows.energyFlat
#print axioms DynamicFlows.energyFlat

#check @DynamicFlows.energyNil
#print axioms DynamicFlows.energyNil

#check @DynamicFlows.energy_congr
#print axioms DynamicFlows.energy_congr

#check @DynamicFlows.energy_nonneg
#print axioms DynamicFlows.energy_nonneg

#check @DynamicFlows.energy_split
#print axioms DynamicFlows.energy_split

#check @DynamicFlows.epochNonneg
#print axioms DynamicFlows.epochNonneg

#check @DynamicFlows.eval_le
#print axioms DynamicFlows.eval_le

#check @DynamicFlows.excessArcs
#print axioms DynamicFlows.excessArcs

#check @DynamicFlows.excessConst
#print axioms DynamicFlows.excessConst

#check @DynamicFlows.excessFallPin
#print axioms DynamicFlows.excessFallPin

#check @DynamicFlows.excessGlue
#print axioms DynamicFlows.excessGlue

#check @DynamicFlows.excessLoop
#print axioms DynamicFlows.excessLoop

#check @DynamicFlows.excessPieces
#print axioms DynamicFlows.excessPieces

#check @DynamicFlows.excessRisePin
#print axioms DynamicFlows.excessRisePin

#check @DynamicFlows.excessShift
#print axioms DynamicFlows.excessShift

#check @DynamicFlows.excessSort
#print axioms DynamicFlows.excessSort

#check @DynamicFlows.excessSummable
#print axioms DynamicFlows.excessSummable

#check @DynamicFlows.excessUncross
#print axioms DynamicFlows.excessUncross

#check @DynamicFlows.extremeCut
#print axioms DynamicFlows.extremeCut

#check @DynamicFlows.extremeOpt
#print axioms DynamicFlows.extremeOpt

#check @DynamicFlows.extremeSpec
#print axioms DynamicFlows.extremeSpec

#check @DynamicFlows.fallGoes
#print axioms DynamicFlows.fallGoes

#check @DynamicFlows.fallNested
#print axioms DynamicFlows.fallNested

#check @DynamicFlows.fallShift
#print axioms DynamicFlows.fallShift

#check @DynamicFlows.feasibleMachine
#print axioms DynamicFlows.feasibleMachine

#check @DynamicFlows.fitsSum
#print axioms DynamicFlows.fitsSum

#check @DynamicFlows.fluxBits
#print axioms DynamicFlows.fluxBits

#check @DynamicFlows.fluxCongr
#print axioms DynamicFlows.fluxCongr

#check @DynamicFlows.fluxConst
#print axioms DynamicFlows.fluxConst

#check @DynamicFlows.fluxEmpty
#print axioms DynamicFlows.fluxEmpty

#check @DynamicFlows.fluxFull
#print axioms DynamicFlows.fluxFull

#check @DynamicFlows.fluxGlue
#print axioms DynamicFlows.fluxGlue

#check @DynamicFlows.fluxNonneg
#print axioms DynamicFlows.fluxNonneg

#check @DynamicFlows.fluxRate
#print axioms DynamicFlows.fluxRate

#check @DynamicFlows.fluxShift
#print axioms DynamicFlows.fluxShift

#check @DynamicFlows.fluxSplit
#print axioms DynamicFlows.fluxSplit

#check @DynamicFlows.fluxStatic
#print axioms DynamicFlows.fluxStatic

#check @DynamicFlows.fluxSubmodular
#print axioms DynamicFlows.fluxSubmodular

#check @DynamicFlows.fluxTails
#print axioms DynamicFlows.fluxTails

#check @DynamicFlows.foldCost
#print axioms DynamicFlows.foldCost

#check @DynamicFlows.foldReference
#print axioms DynamicFlows.foldReference

#check @DynamicFlows.foldl_addStep
#print axioms DynamicFlows.foldl_addStep

#check @DynamicFlows.foldl_better
#print axioms DynamicFlows.foldl_better

#check @DynamicFlows.foldl_congr_mem
#print axioms DynamicFlows.foldl_congr_mem

#check @DynamicFlows.foldl_eqStep
#print axioms DynamicFlows.foldl_eqStep

#check @DynamicFlows.foldl_fixed
#print axioms DynamicFlows.foldl_fixed

#check @DynamicFlows.foldl_grow_length
#print axioms DynamicFlows.foldl_grow_length

#check @DynamicFlows.foldl_grow_stable
#print axioms DynamicFlows.foldl_grow_stable

#check @DynamicFlows.foldl_shift
#print axioms DynamicFlows.foldl_shift

#check @DynamicFlows.foldl_subStep_le
#print axioms DynamicFlows.foldl_subStep_le

#check @DynamicFlows.foldl_subStep_val
#print axioms DynamicFlows.foldl_subStep_val

#check @DynamicFlows.foldr_divStep
#print axioms DynamicFlows.foldr_divStep

#check @DynamicFlows.foldr_push
#print axioms DynamicFlows.foldr_push

#check @DynamicFlows.formCongr
#print axioms DynamicFlows.formCongr

#check @DynamicFlows.formStep
#print axioms DynamicFlows.formStep

#check @DynamicFlows.frameAssemble
#print axioms DynamicFlows.frameAssemble

#check @DynamicFlows.frameCharge
#print axioms DynamicFlows.frameCharge

#check @DynamicFlows.frameFramed
#print axioms DynamicFlows.frameFramed

#check @DynamicFlows.framedZero
#print axioms DynamicFlows.framedZero

#check @DynamicFlows.gain_le
#print axioms DynamicFlows.gain_le

#check @DynamicFlows.gain_level
#print axioms DynamicFlows.gain_level

#check @DynamicFlows.gain_levels
#print axioms DynamicFlows.gain_levels

#check @DynamicFlows.gapSum
#print axioms DynamicFlows.gapSum

#check @DynamicFlows.gcdStep_iterate
#print axioms DynamicFlows.gcdStep_iterate

#check @DynamicFlows.generalExtension
#print axioms DynamicFlows.generalExtension

#check @DynamicFlows.goesConst
#print axioms DynamicFlows.goesConst

#check @DynamicFlows.goesGlue
#print axioms DynamicFlows.goesGlue

#check @DynamicFlows.goesJoin
#print axioms DynamicFlows.goesJoin

#check @DynamicFlows.goesMeet
#print axioms DynamicFlows.goesMeet

#check @DynamicFlows.goesShift
#print axioms DynamicFlows.goesShift

#check @DynamicFlows.gridPos
#print axioms DynamicFlows.gridPos

#check @DynamicFlows.grow_length
#print axioms DynamicFlows.grow_length

#check @DynamicFlows.halving
#print axioms DynamicFlows.halving

#check @DynamicFlows.heldLe
#print axioms DynamicFlows.heldLe

#check @DynamicFlows.heldShift
#print axioms DynamicFlows.heldShift

#check @DynamicFlows.hinge_add_le
#print axioms DynamicFlows.hinge_add_le

#check @DynamicFlows.hinge_convex
#print axioms DynamicFlows.hinge_convex

#check @DynamicFlows.hinge_mono
#print axioms DynamicFlows.hinge_mono

#check @DynamicFlows.improve_length
#print axioms DynamicFlows.improve_length

#check @DynamicFlows.insideData
#print axioms DynamicFlows.insideData

#check @DynamicFlows.interceptData
#print axioms DynamicFlows.interceptData

#check @DynamicFlows.intervalSum
#print axioms DynamicFlows.intervalSum

#check @DynamicFlows.joinWindow
#print axioms DynamicFlows.joinWindow

#check @DynamicFlows.layersData
#print axioms DynamicFlows.layersData

#check @DynamicFlows.layersExist
#print axioms DynamicFlows.layersExist

#check @DynamicFlows.layersOf
#print axioms DynamicFlows.layersOf

#check @DynamicFlows.lead_replicate
#print axioms DynamicFlows.lead_replicate

#check @DynamicFlows.length_le_arcCode
#print axioms DynamicFlows.length_le_arcCode

#check @DynamicFlows.length_le_size
#print axioms DynamicFlows.length_le_size

#check @DynamicFlows.levelAdmissible
#print axioms DynamicFlows.levelAdmissible

#check @DynamicFlows.levelCount
#print axioms DynamicFlows.levelCount

#check @DynamicFlows.levelSum
#print axioms DynamicFlows.levelSum

#check @DynamicFlows.listCross
#print axioms DynamicFlows.listCross

#check @DynamicFlows.lt_two_pow_digits
#print axioms DynamicFlows.lt_two_pow_digits

#check @DynamicFlows.marked_append
#print axioms DynamicFlows.marked_append

#check @DynamicFlows.marked_cons
#print axioms DynamicFlows.marked_cons

#check @DynamicFlows.marked_nil
#print axioms DynamicFlows.marked_nil

#check @DynamicFlows.memFall
#print axioms DynamicFlows.memFall

#check @DynamicFlows.memLevel
#print axioms DynamicFlows.memLevel

#check @DynamicFlows.memRise
#print axioms DynamicFlows.memRise

#check @DynamicFlows.memSide
#print axioms DynamicFlows.memSide

#check @DynamicFlows.mem_pairs
#print axioms DynamicFlows.mem_pairs

#check @DynamicFlows.midCast
#print axioms DynamicFlows.midCast

#check @DynamicFlows.middleCost
#print axioms DynamicFlows.middleCost

#check @DynamicFlows.minCut_length
#print axioms DynamicFlows.minCut_length

#check @DynamicFlows.minCut_spec
#print axioms DynamicFlows.minCut_spec

#check @DynamicFlows.minOpt
#print axioms DynamicFlows.minOpt

#check @DynamicFlows.missCount
#print axioms DynamicFlows.missCount

#check @DynamicFlows.movedData
#print axioms DynamicFlows.movedData

#check @DynamicFlows.nat_lt_two_pow_size
#print axioms DynamicFlows.nat_lt_two_pow_size

#check @DynamicFlows.netEq
#print axioms DynamicFlows.netEq

#check @DynamicFlows.netLower
#print axioms DynamicFlows.netLower

#check @DynamicFlows.newCast
#print axioms DynamicFlows.newCast

#check @DynamicFlows.notMemSide
#print axioms DynamicFlows.notMemSide

#check @DynamicFlows.ofBits_bits
#print axioms DynamicFlows.ofBits_bits

#check @DynamicFlows.oldCast
#print axioms DynamicFlows.oldCast

#check @DynamicFlows.only_eq
#print axioms DynamicFlows.only_eq

#check @DynamicFlows.openingBound
#print axioms DynamicFlows.openingBound

#check @DynamicFlows.optFits
#print axioms DynamicFlows.optFits

#check @DynamicFlows.outMachine
#print axioms DynamicFlows.outMachine

#check @DynamicFlows.partEq
#print axioms DynamicFlows.partEq

#check @DynamicFlows.partLower
#print axioms DynamicFlows.partLower

#check @DynamicFlows.phaseAdd
#print axioms DynamicFlows.phaseAdd

#check @DynamicFlows.phaseAt
#print axioms DynamicFlows.phaseAt

#check @DynamicFlows.phaseMeasurable
#print axioms DynamicFlows.phaseMeasurable

#check @DynamicFlows.phaseMem
#print axioms DynamicFlows.phaseMem

#check @DynamicFlows.pinHead
#print axioms DynamicFlows.pinHead

#check @DynamicFlows.pinTail
#print axioms DynamicFlows.pinTail

#check @DynamicFlows.polyTime_arcP
#print axioms DynamicFlows.polyTime_arcP

#check @DynamicFlows.polyTime_decodeNet
#print axioms DynamicFlows.polyTime_decodeNet

#check @DynamicFlows.polyTime_headP
#print axioms DynamicFlows.polyTime_headP

#check @DynamicFlows.polyTime_lead
#print axioms DynamicFlows.polyTime_lead

#check @DynamicFlows.polyTime_natP
#print axioms DynamicFlows.polyTime_natP

#check @DynamicFlows.polyTime_pairP
#print axioms DynamicFlows.polyTime_pairP

#check @DynamicFlows.polyTime_ratP
#print axioms DynamicFlows.polyTime_ratP

#check @DynamicFlows.polyTime_readArcs
#print axioms DynamicFlows.polyTime_readArcs

#check @DynamicFlows.polyTime_unaryP
#print axioms DynamicFlows.polyTime_unaryP

#check @DynamicFlows.potApply
#print axioms DynamicFlows.potApply

#check @DynamicFlows.potMap
#print axioms DynamicFlows.potMap

#check @DynamicFlows.prodPos
#print axioms DynamicFlows.prodPos

#check @DynamicFlows.quiet
#print axioms DynamicFlows.quiet

#check @DynamicFlows.range
#print axioms DynamicFlows.range

#check @DynamicFlows.rateBits
#print axioms DynamicFlows.rateBits

#check @DynamicFlows.rateCut
#print axioms DynamicFlows.rateCut

#check @DynamicFlows.rateEmpty
#print axioms DynamicFlows.rateEmpty

#check @DynamicFlows.rateFull
#print axioms DynamicFlows.rateFull

#check @DynamicFlows.rateNonneg
#print axioms DynamicFlows.rateNonneg

#check @DynamicFlows.rateUniv
#print axioms DynamicFlows.rateUniv

#check @DynamicFlows.rawCongr
#print axioms DynamicFlows.rawCongr

#check @DynamicFlows.rawNet
#print axioms DynamicFlows.rawNet

#check @DynamicFlows.reach_closed
#print axioms DynamicFlows.reach_closed

#check @DynamicFlows.reach_stable
#print axioms DynamicFlows.reach_stable

#check @DynamicFlows.reach_tree
#print axioms DynamicFlows.reach_tree

#check @DynamicFlows.reads_arcP
#print axioms DynamicFlows.reads_arcP

#check @DynamicFlows.reads_headP
#print axioms DynamicFlows.reads_headP

#check @DynamicFlows.reads_natP
#print axioms DynamicFlows.reads_natP

#check @DynamicFlows.reads_ratP
#print axioms DynamicFlows.reads_ratP

#check @DynamicFlows.reads_unaryP
#print axioms DynamicFlows.reads_unaryP

#check @DynamicFlows.referenceIntegral
#print axioms DynamicFlows.referenceIntegral

#check @DynamicFlows.referenceSlice
#print axioms DynamicFlows.referenceSlice

#check @DynamicFlows.residual_blocked
#print axioms DynamicFlows.residual_blocked

#check @DynamicFlows.rhoSum
#print axioms DynamicFlows.rhoSum

#check @DynamicFlows.riseCount
#print axioms DynamicFlows.riseCount

#check @DynamicFlows.riseGoes
#print axioms DynamicFlows.riseGoes

#check @DynamicFlows.riseNested
#print axioms DynamicFlows.riseNested

#check @DynamicFlows.riseShift
#print axioms DynamicFlows.riseShift

#check @DynamicFlows.scalePhase
#print axioms DynamicFlows.scalePhase

#check @DynamicFlows.scaledCast
#print axioms DynamicFlows.scaledCast

#check @DynamicFlows.scheduleMachine
#print axioms DynamicFlows.scheduleMachine

#check @DynamicFlows.seamLeft
#print axioms DynamicFlows.seamLeft

#check @DynamicFlows.seamRight
#print axioms DynamicFlows.seamRight

#check @DynamicFlows.share_le
#print axioms DynamicFlows.share_le

#check @DynamicFlows.shrinks_arcP
#print axioms DynamicFlows.shrinks_arcP

#check @DynamicFlows.shrinks_natP
#print axioms DynamicFlows.shrinks_natP

#check @DynamicFlows.shrinks_ratP
#print axioms DynamicFlows.shrinks_ratP

#check @DynamicFlows.shrinks_unaryP
#print axioms DynamicFlows.shrinks_unaryP

#check @DynamicFlows.sideBits
#print axioms DynamicFlows.sideBits

#check @DynamicFlows.sideBoth
#print axioms DynamicFlows.sideBoth

#check @DynamicFlows.sideData
#print axioms DynamicFlows.sideData

#check @DynamicFlows.sideFull
#print axioms DynamicFlows.sideFull

#check @DynamicFlows.sideGap
#print axioms DynamicFlows.sideGap

#check @DynamicFlows.sideNil
#print axioms DynamicFlows.sideNil

#check @DynamicFlows.sidesCore
#print axioms DynamicFlows.sidesCore

#check @DynamicFlows.sidesTails
#print axioms DynamicFlows.sidesTails

#check @DynamicFlows.sidesUniform
#print axioms DynamicFlows.sidesUniform

#check @DynamicFlows.sidesValid
#print axioms DynamicFlows.sidesValid

#check @DynamicFlows.singleCross
#print axioms DynamicFlows.singleCross

#check @DynamicFlows.size_add_le
#print axioms DynamicFlows.size_add_le

#check @DynamicFlows.size_add_le_max
#print axioms DynamicFlows.size_add_le_max

#check @DynamicFlows.size_append
#print axioms DynamicFlows.size_append

#check @DynamicFlows.size_aug
#print axioms DynamicFlows.size_aug

#check @DynamicFlows.size_bit_le
#print axioms DynamicFlows.size_bit_le

#check @DynamicFlows.size_bool
#print axioms DynamicFlows.size_bool

#check @DynamicFlows.size_cand
#print axioms DynamicFlows.size_cand

#check @DynamicFlows.size_cons
#print axioms DynamicFlows.size_cons

#check @DynamicFlows.size_def
#print axioms DynamicFlows.size_def

#check @DynamicFlows.size_div2_le
#print axioms DynamicFlows.size_div2_le

#check @DynamicFlows.size_drop_le
#print axioms DynamicFlows.size_drop_le

#check @DynamicFlows.size_fin
#print axioms DynamicFlows.size_fin

#check @DynamicFlows.size_foldl_le
#print axioms DynamicFlows.size_foldl_le

#check @DynamicFlows.size_grow
#print axioms DynamicFlows.size_grow

#check @DynamicFlows.size_improve
#print axioms DynamicFlows.size_improve

#check @DynamicFlows.size_int
#print axioms DynamicFlows.size_int

#check @DynamicFlows.size_int_add_le
#print axioms DynamicFlows.size_int_add_le

#check @DynamicFlows.size_int_mul_le
#print axioms DynamicFlows.size_int_mul_le

#check @DynamicFlows.size_int_sub_le
#print axioms DynamicFlows.size_int_sub_le

#check @DynamicFlows.size_list_le
#print axioms DynamicFlows.size_list_le

#check @DynamicFlows.size_map_range
#print axioms DynamicFlows.size_map_range

#check @DynamicFlows.size_mem
#print axioms DynamicFlows.size_mem

#check @DynamicFlows.size_mul_le
#print axioms DynamicFlows.size_mul_le

#check @DynamicFlows.size_nat
#print axioms DynamicFlows.size_nat

#check @DynamicFlows.size_nat_le
#print axioms DynamicFlows.size_nat_le

#check @DynamicFlows.size_nat_mono
#print axioms DynamicFlows.size_nat_mono

#check @DynamicFlows.size_nil
#print axioms DynamicFlows.size_nil

#check @DynamicFlows.size_none
#print axioms DynamicFlows.size_none

#check @DynamicFlows.size_pair
#print axioms DynamicFlows.size_pair

#check @DynamicFlows.size_pos
#print axioms DynamicFlows.size_pos

#check @DynamicFlows.size_prod
#print axioms DynamicFlows.size_prod

#check @DynamicFlows.size_pull
#print axioms DynamicFlows.size_pull

#check @DynamicFlows.size_rat
#print axioms DynamicFlows.size_rat

#check @DynamicFlows.size_reach
#print axioms DynamicFlows.size_reach

#check @DynamicFlows.size_reroute
#print axioms DynamicFlows.size_reroute

#check @DynamicFlows.size_reverse
#print axioms DynamicFlows.size_reverse

#check @DynamicFlows.size_some
#print axioms DynamicFlows.size_some

#check @DynamicFlows.size_sublist
#print axioms DynamicFlows.size_sublist

#check @DynamicFlows.size_table
#print axioms DynamicFlows.size_table

#check @DynamicFlows.size_tail_le
#print axioms DynamicFlows.size_tail_le

#check @DynamicFlows.size_take_le
#print axioms DynamicFlows.size_take_le

#check @DynamicFlows.size_unary
#print axioms DynamicFlows.size_unary

#check @DynamicFlows.size_unit
#print axioms DynamicFlows.size_unit

#check @DynamicFlows.size_val
#print axioms DynamicFlows.size_val

#check @DynamicFlows.size_word
#print axioms DynamicFlows.size_word

#check @DynamicFlows.sk_side
#print axioms DynamicFlows.sk_side

#check @DynamicFlows.sk_three
#print axioms DynamicFlows.sk_three

#check @DynamicFlows.sk_two
#print axioms DynamicFlows.sk_two

#check @DynamicFlows.slices
#print axioms DynamicFlows.slices

#check @DynamicFlows.solveNet
#print axioms DynamicFlows.solveNet

#check @DynamicFlows.solveSpec
#print axioms DynamicFlows.solveSpec

#check @DynamicFlows.splitWindow
#print axioms DynamicFlows.splitWindow

#check @DynamicFlows.spread_mono
#print axioms DynamicFlows.spread_mono

#check @DynamicFlows.squeezeFall
#print axioms DynamicFlows.squeezeFall

#check @DynamicFlows.squeezeLow
#print axioms DynamicFlows.squeezeLow

#check @DynamicFlows.squeezeRise
#print axioms DynamicFlows.squeezeRise

#check @DynamicFlows.squeezeTop
#print axioms DynamicFlows.squeezeTop

#check @DynamicFlows.st_one
#print axioms DynamicFlows.st_one

#check @DynamicFlows.st_three
#print axioms DynamicFlows.st_three

#check @DynamicFlows.st_two
#print axioms DynamicFlows.st_two

#check @DynamicFlows.st_zero
#print axioms DynamicFlows.st_zero

#check @DynamicFlows.startsOpening
#print axioms DynamicFlows.startsOpening

#check @DynamicFlows.staticBits
#print axioms DynamicFlows.staticBits

#check @DynamicFlows.stepsCast
#print axioms DynamicFlows.stepsCast

#check @DynamicFlows.stepsLe
#print axioms DynamicFlows.stepsLe

#check @DynamicFlows.stopsClosing
#print axioms DynamicFlows.stopsClosing

#check @DynamicFlows.subStep_total
#print axioms DynamicFlows.subStep_total

#check @DynamicFlows.sumAs
#print axioms DynamicFlows.sumAs

#check @DynamicFlows.sumOut
#print axioms DynamicFlows.sumOut

#check @DynamicFlows.sumPick
#print axioms DynamicFlows.sumPick

#check @DynamicFlows.sum_entry
#print axioms DynamicFlows.sum_entry

#check @DynamicFlows.sum_single
#print axioms DynamicFlows.sum_single

#check @DynamicFlows.summableOut
#print axioms DynamicFlows.summableOut

#check @DynamicFlows.switchData
#print axioms DynamicFlows.switchData

#check @DynamicFlows.tallyCard
#print axioms DynamicFlows.tallyCard

#check @DynamicFlows.tallyLe
#print axioms DynamicFlows.tallyLe

#check @DynamicFlows.tightFirst
#print axioms DynamicFlows.tightFirst

#check @DynamicFlows.tightLast
#print axioms DynamicFlows.tightLast

#check @DynamicFlows.tightMiddle
#print axioms DynamicFlows.tightMiddle

#check @DynamicFlows.timesBound
#print axioms DynamicFlows.timesBound

#check @DynamicFlows.totalSplit
#print axioms DynamicFlows.totalSplit

#check @DynamicFlows.totalSummable
#print axioms DynamicFlows.totalSummable

#check @DynamicFlows.tree_foldl
#print axioms DynamicFlows.tree_foldl

#check @DynamicFlows.unitPos
#print axioms DynamicFlows.unitPos

#check @DynamicFlows.update_sk_side
#print axioms DynamicFlows.update_sk_side

#check @DynamicFlows.update_sk_three
#print axioms DynamicFlows.update_sk_three

#check @DynamicFlows.update_sk_two
#print axioms DynamicFlows.update_sk_two

#check @DynamicFlows.update_st_one
#print axioms DynamicFlows.update_st_one

#check @DynamicFlows.update_st_three
#print axioms DynamicFlows.update_st_three

#check @DynamicFlows.update_st_two
#print axioms DynamicFlows.update_st_two

#check @DynamicFlows.update_st_zero
#print axioms DynamicFlows.update_st_zero

#check @DynamicFlows.weightCast
#print axioms DynamicFlows.weightCast

#check @DynamicFlows.weightNonneg
#print axioms DynamicFlows.weightNonneg

#check @DynamicFlows.weight_lt
#print axioms DynamicFlows.weight_lt

#check @DynamicFlows.windows
#print axioms DynamicFlows.windows
